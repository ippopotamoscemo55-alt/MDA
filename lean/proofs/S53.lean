import Mathlib

/-- Spazio indiscreto: gli unici aperti sono ∅ e X. -/
class MdaIndiscrete (X : Type*) [TopologicalSpace X] : Prop where
  isOpen_trivial : ∀ s : Set X, IsOpen s → s = ∅ ∨ s = Set.univ

theorem mda_s53 (X : Type*) [TopologicalSpace X] [MdaIndiscrete X] (s : Set X) (hs : IsClosed s) :
    MdaIndiscrete s := by
  refine ⟨fun u hu => ?_⟩
  obtain ⟨v, hv, rfl⟩ := isOpen_induced_iff.mp hu
  rcases MdaIndiscrete.isOpen_trivial v hv with rfl | rfl
  · left; ext x; simp
  · right; ext x; simp
