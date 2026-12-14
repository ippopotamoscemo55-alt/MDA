import Families
-- Proof-only encoding. No enumeration of arbitrary predicates at runtime.
namespace MDA.Encoding
theorem exists_mask (p : Nat → Prop) (n : Nat) :
    ∃ a < 2^n, ∀ i < n, (a.testBit i = true ↔ p i) := by
 induction n with
 | zero => exact ⟨0,by decide,by simp⟩
 | succ n ih =>
   obtain ⟨a,ha,h⟩ := ih
   have lt : 2^n < 2^(n+1) := by
     rw [Nat.pow_succ]
     have := Nat.two_pow_pos n
     omega
   by_cases pn : p n
   · refine ⟨a ||| 2^n, Nat.or_lt_two_pow (Nat.lt_trans ha lt) lt, ?_⟩
     intro i hi
     by_cases eq : n = i
     · subst i
       simp [Nat.testBit_or,pn]
     · simpa [Nat.testBit_or,Nat.testBit_two_pow,eq] using h i (by omega)
   · refine ⟨a,Nat.lt_trans ha lt,?_⟩
     intro i hi
     by_cases eq : n = i
     · subst i
       simp [Nat.testBit_lt_two_pow ha,pn]
     exact h i (by omega)

variable {n : Nat}
abbrev Sub (n : Nat) := Fin n → Prop
def decode (a : Fin (2^n)) : Sub n := fun i => a.val.testBit i.val = true

theorem onto (p : Sub n) : ∃ a : Fin (2^n), decode a = p := by
 obtain ⟨a,ha,h⟩ := exists_mask (fun i => ∃ hi : i < n, p ⟨i,hi⟩) n
 refine ⟨⟨a,ha⟩,?_⟩
 funext i
 apply propext
 simpa [decode,i.isLt] using h i.val i.isLt

theorem unique {a b : Fin (2^n)} (h : decode a = decode b) : a = b := by
 apply Fin.ext
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases hi : i < n
 · have hi' := congrFun h ⟨i,hi⟩
   change (a.val.testBit i = true) = (b.val.testBit i = true) at hi'
   cases hx : a.val.testBit i <;> cases hy : b.val.testBit i <;> simp_all
 · have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
   rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt le),
       Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt le)]

noncomputable def encode (p : Sub n) : Fin (2^n) := Classical.choose (onto p)
theorem roundtrip (p : Sub n) : decode (encode p) = p := Classical.choose_spec (onto p)
theorem inverse (a : Fin (2^n)) : encode (decode a) = a := unique (roundtrip _)

def family (f : Fin (2^(2^n))) (p : Sub n) : Prop := decode f (encode p)
theorem families (B : Sub n → Prop) : ∃ f : Fin (2^(2^n)), family f = B := by
 obtain ⟨f,h⟩ := onto (fun a : Fin (2^n) => B (decode a))
 refine ⟨f,?_⟩
 funext p
 simp only [family,h,roundtrip]

theorem family_unique {a b : Fin (2^(2^n))} (h : family a = family b) : a = b := by
 apply unique
 funext i
 have e := congrFun h (decode i)
 simpa only [family,inverse] using e

#print axioms roundtrip
#print axioms inverse
#print axioms families
#print axioms family_unique
end MDA.Encoding

namespace MDA.Encoding
-- A bridge from the actual finite union fold to extensional family membership.
theorem union_transfer {n : Nat} (f : Fin (2^(2^n))) (i : Fin n) :
    (MDA.Families.unionFrom (List.range (2^n)) f.val 0).testBit i.val = true ↔
      ∃ U : Sub n, family f U ∧ U i := by
 rw [MDA.Families.member_union]
 constructor
 · rintro ⟨a,ha,h,q⟩
   refine ⟨decode ⟨a,ha⟩,?_,q⟩
   rw [family,inverse]
   exact h
 · rintro ⟨U,h,q⟩
   refine ⟨(encode U).val,(encode U).isLt,h,?_⟩
   change decode (encode U) i
   rw [roundtrip]
   exact q

#print axioms union_transfer
end MDA.Encoding
