import Mathlib

/-- Spazio indiscreto: gli unici aperti sono ∅ e X. -/
class MdaIndiscrete (X : Type*) [TopologicalSpace X] : Prop where
  isOpen_trivial : ∀ s : Set X, IsOpen s → s = ∅ ∨ s = Set.univ

theorem mda_s54 (X : Type*) [TopologicalSpace X] [MdaIndiscrete X] (r : Setoid X) :
    MdaIndiscrete (Quotient r) := by
  refine ⟨fun u hu => ?_⟩
  have hpre : IsOpen (Quotient.mk r ⁻¹' u) := hu
  rcases MdaIndiscrete.isOpen_trivial _ hpre with h | h
  · left
    ext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    constructor
    · intro hx
      have hx' : x ∈ Quotient.mk r ⁻¹' u := hx
      rw [h] at hx'
      simp at hx'
    · intro hx
      simp at hx
  · right
    ext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      have hx' : x ∈ Quotient.mk r ⁻¹' u := by rw [h]; exact Set.mem_univ _
      exact hx'
