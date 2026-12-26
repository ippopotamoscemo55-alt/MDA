import Core
import Masks
import Families

namespace MDA.Core
open MDA.Masks
-- No mask operations on compound terms in this interpretation.
def Term.denote (m : Space) (e : Env) : Term → Nat → Prop
 | .var x, i => mem (e x) i
 | .sing x, i => e x = i
 | .unionF f, i => ∃ a < 2^m.n, mem (e f) a ∧ mem a i
 | .neg a, i => ¬ a.denote m e i
 | .interior a, i => ∃ u ∈ m.opens, (∀ j, mem u j → a.denote m e j) ∧ mem u i
 | .cl a, i => ∀ u ∈ m.opens, mem u i → ∃ j, mem u j ∧ a.denote m e j
 | .meet a b, i => a.denote m e i ∧ b.denote m e i
 | .join a b, i => a.denote m e i ∨ b.denote m e i

theorem term_correct (m : Space) (e : Env)
    (valid : ∀ u ∈ m.opens, ∀ j, mem u j → j < m.n)
    (t : Term) (i : Nat) (hi : i < m.n) :
    mem (t.val m e) i ↔ t.denote m e i := by
 induction t generalizing i with
 | var x => exact Iff.rfl
 | sing x => exact Masks.sing (e x) i
 | unionF f => exact Families.member_union m.n (e f) i
 | neg a ha => exact (Masks.compl m.n _ i hi).trans (not_congr (ha i hi))
 | meet a b ha hb => exact (Masks.meet _ _ i).trans (and_congr (ha i hi) (hb i hi))
 | join a b ha hb => exact (Masks.join _ _ i).trans (or_congr (ha i hi) (hb i hi))
 | interior a ha =>
   refine (Masks.interior_spec (a.val m e) i m.opens).trans ?_
   simp only [Term.denote]
   constructor
   · rintro ⟨u,hu,h,p⟩
     exact ⟨u,hu,fun j q => (ha j (valid u hu j q)).mp (h j q),p⟩
   · rintro ⟨u,hu,h,p⟩
     exact ⟨u,hu,fun j q => (ha j (valid u hu j q)).mpr (h j q),p⟩
 | cl a ha =>
   refine (Masks.closure_spec (a.val m e) i m.n m.opens hi valid).trans ?_
   simp only [Term.denote]
   constructor
   · intro h u hu p
     obtain ⟨j,q,r⟩ := h u hu p
     exact ⟨j,q,(ha j (valid u hu j q)).mp r⟩
   · intro h u hu p
     obtain ⟨j,q,r⟩ := h u hu p
     exact ⟨j,q,(ha j (valid u hu j q)).mpr r⟩

#print axioms term_correct
end MDA.Core

namespace MDA.Core
open MDA.Masks
theorem valid_points {m : Space} (h : m.valid = true) :
    ∀ u ∈ m.opens, ∀ j, mem u j → j < m.n := by
  simp only [Space.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro u hu j p
  have b := (h.2 u hu).1
  unfold Space.full at b
  have pos : 0 < 2^m.n := Nat.two_pow_pos _
  apply Classical.byContradiction
  intro hj
  have up : 2^m.n ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have bd : u < 2^j := by omega
  unfold mem at p
  rw [Nat.testBit_lt_two_pow bd] at p
  contradiction

theorem on_space (m : Space) (h : m.valid = true) (e : Env) (t : Term) (i : Nat)
    (hi : i < m.n) : mem (t.val m e) i ↔ t.denote m e i :=
  term_correct m e (valid_points h) t i hi
#print axioms on_space
end MDA.Core
