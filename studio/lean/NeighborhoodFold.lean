import Word32
namespace MDA.NeighborhoodFold
open MDA.Core MDA.Masks

-- Table construction by least open neighbourhoods, indexed by point.
abbrev Neighbours := Nat → Nat
def fill (N : Neighbours) (a : Nat) (xs : List Nat) (z : Nat) :=
 xs.foldl (fun u i => if N i &&& a == N i then u ||| (1 <<< i) else u) z
def interior (m : Core.Space) (N : Neighbours) (a : Nat) :=
 fill N a (List.range m.n) 0

def check (m : Core.Space) (N : Neighbours) : Bool :=
 (List.range m.n).all fun i =>
   m.opens.contains (N i) && (N i).testBit i &&
   m.opens.all (fun b => !(b.testBit i) || (N i &&& b == N i))

theorem fill_spec (N : Neighbours) (a : Nat) (xs : List Nat) (z j : Nat) :
    mem (fill N a xs z) j ↔ mem z j ∨
      (j ∈ xs ∧ ∀ k, mem (N j) k → mem a k) := by
 induction xs generalizing z with
 | nil => simp [fill]
 | cons i xs ih =>
   change mem (fill N a xs (if N i &&& a == N i then z ||| (1 <<< i) else z)) j ↔ _
   rw [ih]
   by_cases e : i = j
   · subst i
     by_cases h : N j &&& a = N j
     · simp [h,join,mem,Nat.one_shiftLeft]
       exact Or.inr ((Masks.sub _ _).mp h)
     · simp [h,← Masks.sub]
   · have no : ¬ mem (1 <<< i) j := fun p => e ((Masks.sing i j).mp p)
     split <;> simp [join,no,Ne.symm e]

theorem interior_correct (m : Core.Space) (valid : m.valid = true)
    (N : Neighbours) (ok : check m N = true) (a : Nat) :
    interior m N a = m.inside a := by
 simp only [check,List.all_eq_true,List.mem_range,Bool.and_eq_true,List.contains_iff_mem,
   Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
 apply Nat.eq_of_testBit_eq
 intro i
 have e : mem (interior m N a) i ↔ mem (m.inside a) i := by
   refine (fill_spec N a (List.range m.n) 0 i).trans (Iff.trans ?_ (Masks.interior_spec a i m.opens).symm)
   simp only [List.mem_range]
   constructor
   · rintro (p | ⟨hi,q⟩)
     · simp [mem] at p
     · exact ⟨N i,(ok i hi).1.1,q,(ok i hi).1.2⟩
   · rintro ⟨b,hb,p,q⟩
     have hi := valid_points valid b hb i q
     have le := (ok i hi).2 b hb
     unfold mem at q
     have eq := le.resolve_left (by simp [q])
     exact Or.inr ⟨hi,fun k t => p k ((Masks.sub _ _).mp eq k t)⟩
 unfold mem at e
 cases x : (interior m N a).testBit i <;> cases y : (m.inside a).testBit i <;> simp_all

theorem open_correct (m : Core.Space) (valid : m.valid = true)
    (N : Neighbours) (ok : check m N = true) (a : Nat) :
    interior m N a = a ↔ a ∈ m.opens := by
 rw [interior_correct m valid N ok,Word32.fixed_open valid]

open MDA.Word32
def fillWords (N : Neighbours) (a : Nat) (xs : List Nat) (z : Word) :=
 xs.foldl (fun u i => if word (N i) &&& word a == word (N i)
    then u ||| single i else u) z

theorem word_fill (N : Neighbours) (a : Nat) (ha : Safe a)
    (xs : List Nat) (ok : ∀ i ∈ xs, i < 31 ∧ Safe (N i)) (z : Nat) :
    fillWords N a xs (word z) = word (fill N a xs z) := by
 induction xs generalizing z with
 | nil => rfl
 | cons i xs ih =>
   have rest := ih (fun j hj => ok j (by simp [hj]))
   obtain ⟨le,safe⟩ := ok i (by simp)
   have eq : word (N i) &&& word a = word (N i) ↔ N i &&& a = N i := by
     constructor
     · intro p
       simpa only [BitVec.toNat_and,exactNat safe,exactNat ha] using congrArg BitVec.toNat p
     · intro p
       unfold word
       rw [← BitVec.ofNat_and,p]
   change fillWords N a xs (if word (N i) &&& word a == word (N i) then word z ||| single i else word z) =
     word (fill N a xs (if N i &&& a == N i then z ||| (1 <<< i) else z))
   have orw : ∀ a b, word a ||| word b = word (a ||| b) := fun _ _ => BitVec.ofNat_or.symm
   simp only [beq_iff_eq,eq,shift le,Nat.one_shiftLeft,orw]
   split
   · exact rest (z ||| 2^i)
   · exact rest z

def unionWords (f : Nat) (xs : List Nat) (z : Word) :=
 xs.foldl (fun u b => if (word f &&& single b).toInt != 0 then u ||| word b else u) z

theorem union_words (f : Nat) (hf : Safe f) (xs : List Nat) (le : ∀ b ∈ xs, b < 31) (z : Nat) :
    unionWords f xs (word z) = word (Families.unionFrom xs f z) := by
 induction xs generalizing z with
 | nil => rfl
 | cons i xs ih =>
   have rest := ih (fun j hj => le j (by simp [hj]))
   have p := le i (by simp)
   change unionWords f xs (if (word f &&& single i).toInt != 0 then word z ||| word i else word z) =
     word (Families.unionFrom xs f (if f.testBit i then z ||| i else z))
   have orw : word z ||| word i = word (z ||| i) := BitVec.ofNat_or.symm
   simp only [bne_iff_ne,member hf p,orw]
   split
   · exact rest (z ||| i)
   · exact rest z

theorem init_inside (m : Core.Space) (v : m.valid = true) (size : m.n ≤ 5)
    (N : Neighbours) (ok : check m N = true) (a : Nat) (ha : a ∈ m.domain .S) :
    fillWords N a (List.range m.n) (word 0) = word (m.inside a) := by
 have b : 2^m.n ≤ 2^5 := Nat.pow_le_pow_right (by decide) size
 simp only [Core.Space.domain,List.mem_range] at ha
 rw [← interior_correct m v N ok]
 apply word_fill N a (by unfold Safe; omega)
 intro i hi
 simp only [check,List.all_eq_true,List.contains_iff_mem,Bool.and_eq_true] at ok
 have p := (ok i hi).1.1
 simp only [Core.Space.valid,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
 have z := (v.2 _ p).1
 simp only [List.mem_range] at hi
 unfold Core.Space.full at z
 unfold Safe
 omega

theorem init_union (m : Core.Space) (size : m.n ≤ 3) (f : Nat) (hf : f ∈ m.domain .F) :
    unionWords f (m.domain .S) (word 0) = word (Families.unionFrom (m.domain .S) f 0) := by
 apply union_words f (family_safe size hf)
 intro b hb
 simp only [Core.Space.domain,List.mem_range] at hb
 exact Nat.lt_trans hb (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) size) (by decide))

#print axioms init_inside
#print axioms init_union
#print axioms open_correct
end MDA.NeighborhoodFold
