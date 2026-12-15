import Transfer
namespace MDA.Word32
abbrev Word := BitVec 32
def word (x : Nat) := BitVec.ofNat 32 x
def Safe (x : Nat) := x < 2^31
variable {a b i : Nat}

theorem exactNat (h : Safe a) : (word a).toNat = a := by
 unfold Safe at h
 exact Nat.mod_eq_of_lt (by omega : a < 2^32)

theorem signed {v : Word} (h : Safe v.toNat) : v.toInt = (v.toNat : Int) := by
 unfold Safe at h
 exact BitVec.toInt_eq_toNat_of_lt (by omega)

theorem exactInt (h : Safe a) : (word a).toInt = (a : Int) := by
 rw [signed (by rwa [exactNat h]),exactNat h]

theorem meet (ha : Safe a) (_hb : Safe b) :
    (word a &&& word b).toInt = ((a &&& b : Nat) : Int) := by
 unfold word
 rw [← BitVec.ofNat_and]
 exact exactInt (Nat.lt_of_le_of_lt Nat.and_le_left ha)

theorem join (ha : Safe a) (hb : Safe b) :
    (word a ||| word b).toInt = ((a ||| b : Nat) : Int) := by
 unfold word
 rw [← BitVec.ofNat_or]
 exact exactInt (Nat.or_lt_two_pow ha hb)

theorem xor (ha : Safe a) (hb : Safe b) :
    (word a ^^^ word b).toInt = ((a ^^^ b : Nat) : Int) := by
 unfold word
 rw [← BitVec.ofNat_xor]
 exact exactInt (Nat.xor_lt_two_pow ha hb)

-- JS shifts first reduce the distance modulo 32.
def single (i : Nat) : Word := word 1 <<< (i % 32)
theorem shift (hi : i < 31) : single i = word (2^i) := by
 apply BitVec.eq_of_toNat_eq
 simp [single,word,BitVec.toNat_shiftLeft,Nat.mod_eq_of_lt (show i < 32 by omega),Nat.shiftLeft_eq]

theorem power (hi : i < 31) : Safe (2^i) :=
 Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : i ≤ 30)) (by decide : 2^30 < 2^31)

theorem single_signed (hi : i < 31) : (single i).toInt = ((2^i : Nat) : Int) := by
 rw [shift hi,exactInt (power hi)]

theorem member (ha : Safe a) (hi : i < 31) :
    (word a &&& single i).toInt ≠ 0 ↔ a.testBit i = true := by
 rw [shift hi,meet ha (power hi)]
 have law : a &&& 2^i = if a.testBit i then 2^i else 0 := by
   apply Nat.eq_of_testBit_eq
   intro j
   by_cases e : i = j
   · subst j
     cases h : a.testBit i <;> simp [h]
   · cases h : a.testBit i <;> simp [Nat.testBit_two_pow,e,h]
 rw [law]
 cases h : a.testBit i <;> simp
 have := Nat.two_pow_pos i
 omega

theorem sub_word (x y : Word) :
    x &&& ~~~y = 0 ↔ x &&& y = x := by
 constructor
 · intro h
   ext i
   have p := congrArg (fun z : Word => z[i]) h
   simp at p ⊢
   cases hx : x[i] <;> cases hy : y[i] <;> simp_all
 · intro h
   rw [← h,BitVec.and_assoc,BitVec.and_not_self]
   exact BitVec.and_zero

theorem sub (ha : Safe a) (hb : Safe b) :
    word a &&& ~~~word b = 0 ↔ a &&& b = a := by
 rw [sub_word]
 constructor
 · intro h
   have eq := congrArg BitVec.toNat h
   simpa [exactNat ha,exactNat hb] using eq
 · intro h
   unfold word
   rw [← BitVec.ofNat_and,h]

theorem andNot_signed (ha : Safe a) (b : Nat) :
    (word a &&& ~~~word b).toInt = ((word a &&& ~~~word b).toNat : Int) := by
 apply signed
 rw [BitVec.toNat_and,exactNat ha]
 exact Nat.lt_of_le_of_lt Nat.and_le_left ha

theorem sub_signed (ha : Safe a) (hb : Safe b) :
    (word a &&& ~~~word b).toInt = 0 ↔ ∀ i, Masks.mem a i → Masks.mem b i := by
 rw [andNot_signed ha,← Masks.sub,← sub ha hb]
 constructor
 · intro h
   apply BitVec.eq_of_toNat_eq
   change (word a &&& ~~~word b).toNat = 0
   omega
 · intro h
   rw [h]
   rfl

open MDA.Core
variable {m : Core.Space} {s : Scope} {e : Env}
    {g : General.Assignment (Fin m.n)}

theorem term_bound (h : m.valid = true) (r : Transfer.Agree s e g)
    (t : Term) (ok : t.ok s = true) : t.val m e < 2^m.n := by
 have rep := Transfer.terms h r t ok
 rw [rep.eq (Transfer.encoded _)]
 exact (Encoding.encode _).isLt

theorem term_safe (h : m.valid = true) (r : Transfer.Agree s e g)
    (t : Term) (ok : t.ok s = true) (size : m.n ≤ 5) : Safe (t.val m e) :=
 Nat.lt_of_lt_of_le (term_bound h r t ok) (Nat.pow_le_pow_right (by decide) (by omega))

theorem point_shift (r : Transfer.Agree s e g) (x : String)
    (ok : s x = some .X) (size : m.n ≤ 5) : e x < 31 := by
 obtain ⟨i,_,p⟩ := r.pt x ok
 rw [p]
 exact Nat.lt_trans i.isLt (by omega)

theorem family_shift (h : m.valid = true) (r : Transfer.Agree s e g)
    (t : Term) (ok : t.ok s = true) (size : m.n ≤ 3) : t.val m e < 31 :=
 Nat.lt_trans (term_bound h r t ok)
   (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) size) (by decide))

theorem family_safe (size : m.n ≤ 3) (ha : a ∈ m.domain .F) : Safe a := by
 simp only [Core.Space.domain,List.mem_range] at ha
 exact Nat.lt_trans ha (power (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) size) (by decide)))

theorem family_member (h : m.valid = true) (r : Transfer.Agree s e g)
    (t : Term) (ok : t.ok s = true) (size : m.n ≤ 3) (ha : a ∈ m.domain .F) :
    (word a &&& single (t.val m e)).toInt ≠ 0 ↔ a.testBit (t.val m e) = true :=
 member (family_safe size ha) (family_shift h r t ok size)

-- The sign bit and wrapped shift prevent a naive enlargement of the bound.
example : (single 31).toInt = -2147483648 := by decide
example : single 32 = single 0 := by decide
#print axioms sub_signed
#print axioms member
#print axioms term_safe
#print axioms family_member
end MDA.Word32

namespace MDA.Word32
open MDA.Core MDA.Masks
variable {m : Core.Space}

theorem inside_open (h : m.valid = true) (a : Nat) : m.inside a ∈ m.opens := by
 obtain ⟨b,hb,p⟩ := Transfer.unionList h (fun u => ∀ j, mem u j → mem a j) m.opens (fun _ q => q)
 have eq : m.inside a = b := by
   apply Nat.eq_of_testBit_eq
   intro i
   have e : mem (m.inside a) i ↔ mem b i := (Masks.interior_spec a i m.opens).trans (p i).symm
   unfold mem at e
   cases u : (m.inside a).testBit i <;> cases v : b.testBit i <;> simp_all
 rw [eq]
 exact hb

theorem fixed_open (h : m.valid = true) (a : Nat) : m.inside a = a ↔ a ∈ m.opens := by
 constructor
 · intro p
   exact p ▸ inside_open h a
 · intro p
   apply Nat.eq_of_testBit_eq
   intro i
   have e : mem (m.inside a) i ↔ mem a i := by
     refine (Masks.interior_spec a i m.opens).trans ?_
     constructor
     · rintro ⟨b,_,sub,u⟩
       exact sub i u
     · exact fun u => ⟨a,p,fun _ q => q,u⟩
   unfold mem at e
   cases u : (m.inside a).testBit i <;> cases v : a.testBit i <;> simp_all

theorem fixed_closed (h : m.valid = true) (a : Nat) :
    m.inside (m.compl a) = m.compl a ↔ a ∈ m.domain .C := by
 rw [fixed_open h]
 simp only [Core.Space.domain,List.mem_map]
 have inv : ∀ b, m.compl (m.compl b) = b := by
   intro b
   simp [Core.Space.compl,←Nat.xor_assoc]
 constructor
 · exact fun q => ⟨_,q,inv _⟩
 · rintro ⟨b,hb,rfl⟩
   rwa [inv]

#print axioms fixed_open
#print axioms fixed_closed
end MDA.Word32

namespace MDA.Word32
open MDA.Core
variable {m : Core.Space} {s : Scope} {e : Env}
    {g : General.Assignment (Fin m.n)}

-- Treat the two precomputed tables as specified by Core.
def evalSet (m : Core.Space) (e : Env) : Term → Word
 | .var x => word (e x)
 | .sing x => single (e x)
 | .unionF f => word ((Term.unionF f).val m e)
 | .neg a => word m.full ^^^ evalSet m e a
 | .interior a => word (m.inside (evalSet m e a).toNat)
 | .cl a => word m.full ^^^ word (m.inside (word m.full ^^^ evalSet m e a).toNat)
 | .meet a b => evalSet m e a &&& evalSet m e b
 | .join a b => evalSet m e a ||| evalSet m e b

theorem full_safe (size : m.n ≤ 5) : Safe m.full := by
 have b : 2^m.n ≤ 2^5 := Nat.pow_le_pow_right (by decide) size
 unfold Safe Core.Space.full
 omega

theorem compl_safe (size : m.n ≤ 5) {a : Nat} (ha : Safe a) : Safe (m.compl a) :=
 Nat.xor_lt_two_pow (full_safe size) ha

theorem evalSet_word (h : m.valid = true) (r : Transfer.Agree s e g)
    (size : m.n ≤ 5) (t : Term) (ok : t.ok s = true) :
    evalSet m e t = word (t.val m e) := by
 induction t with
 | var | unionF => rfl
 | sing x =>
   have p := point_shift r x (by simpa [Term.ok] using ok) size
   simp only [evalSet,shift p,Term.val,Nat.one_shiftLeft]
 | meet a b ha hb | join a b ha hb =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   simp [evalSet,Term.val,ha p,hb q,word]
 | neg a ha => simp [evalSet,Term.val,ha ok,Core.Space.compl,word]
 | interior a ha =>
   rw [evalSet,ha ok,exactNat (term_safe h r a ok size),Term.val]
 | cl a ha =>
   have p := compl_safe size (term_safe h r a ok size)
   have xorw : ∀ a b, word a ^^^ word b = word (a ^^^ b) := fun _ _ => BitVec.ofNat_xor.symm
   unfold Core.Space.compl at p
   rw [evalSet,ha ok,xorw,xorw,exactNat p,Term.val]
   rfl

theorem evalSet_signed (h : m.valid = true) (r : Transfer.Agree s e g)
    (size : m.n ≤ 5) (t : Term) (ok : t.ok s = true) :
    (evalSet m e t).toInt = (t.val m e : Int) := by
 rw [evalSet_word h r size t ok,exactInt (term_safe h r t ok size)]

def evalAtom (m : Core.Space) (e : Env) : Atom → Bool
 | .eq x y => e x == e y
 | .mem x a => (evalSet m e a &&& single (e x)).toInt != 0
 | .member a f => (word (e f) &&& single (evalSet m e a).toNat).toInt != 0
 | .sub a b => (evalSet m e a &&& ~~~evalSet m e b).toInt == 0
 | .disj a b => (evalSet m e a &&& evalSet m e b).toInt == 0
 | .same a b => evalSet m e a == evalSet m e b
 | .opened a => m.inside (evalSet m e a).toNat == (evalSet m e a).toNat
 | .closed a =>
   let z := (word m.full ^^^ evalSet m e a).toNat
   m.inside z == z

theorem atom_correct (h : m.valid = true) (r : Transfer.Agree s e g)
    (size : m.n ≤ 5)
    (families : ∀ x, s x = some .F → m.n ≤ 3 ∧ e x ∈ m.domain .F)
    (u : Atom) (ok : u.ok s = true) :
    evalAtom m e u = true ↔ General.atom (Transfer.space m h) g u := by
 refine Iff.trans ?_ (Transfer.atoms h r u ok)
 rw [← Atom.correct]
 cases u with
 | eq => exact Iff.rfl
 | mem x a =>
   simp only [Atom.ok,Bool.and_eq_true,beq_iff_eq] at ok
   simp only [evalAtom,Atom.run,bne_iff_ne,evalSet_word h r size a ok.2]
   exact member (term_safe h r a ok.2 size) (point_shift r x ok.1 size)
 | member a f =>
   simp only [Atom.ok,Bool.and_eq_true,beq_iff_eq] at ok
   obtain ⟨le,dom⟩ := families f ok.2
   simp only [evalAtom,Atom.run,bne_iff_ne,evalSet_word h r size a ok.1,exactNat (term_safe h r a ok.1 size)]
   exact family_member h r a ok.1 le dom
 | sub a b =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   simp only [evalAtom,Atom.run,beq_iff_eq,evalSet_word h r size a p,evalSet_word h r size b q]
   rw [sub_signed (term_safe h r a p size) (term_safe h r b q size),Masks.sub]
 | disj a b =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   simp only [evalAtom,Atom.run,beq_iff_eq,evalSet_word h r size a p,evalSet_word h r size b q]
   rw [meet (term_safe h r a p size) (term_safe h r b q size)]
   omega
 | same a b =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   simp only [evalAtom,Atom.run,beq_iff_eq,evalSet_word h r size a p,evalSet_word h r size b q]
   constructor
   · intro eq
     simpa only [exactNat (term_safe h r a p size),exactNat (term_safe h r b q size)] using congrArg BitVec.toNat eq
   · exact congrArg word
 | opened a =>
   simp only [evalAtom,Atom.run,beq_iff_eq,evalSet_word h r size a ok,exactNat (term_safe h r a ok size),List.contains_iff_mem]
   exact fixed_open h _
 | closed a =>
   have p := compl_safe size (term_safe h r a ok size)
   have eq : word m.full ^^^ word (a.val m e) = word (m.compl (a.val m e)) := BitVec.ofNat_xor.symm
   simp only [evalAtom,Atom.run,beq_iff_eq,evalSet_word h r size a ok,eq,exactNat p,List.contains_iff_mem]
   exact fixed_closed h _

#print axioms evalSet_signed
#print axioms atom_correct
end MDA.Word32
