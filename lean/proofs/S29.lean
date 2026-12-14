import Mathlib

theorem mda_s29 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y] :
    T1Space (X ⊕ Y) := by
  refine ⟨fun x => ?_⟩
  rw [isClosed_sum_iff]
  rcases x with a | a
  · have h1 : (Sum.inl ⁻¹' {(Sum.inl a : X ⊕ Y)} : Set X) = {a} := by ext; simp
    have h2 : (Sum.inr ⁻¹' {(Sum.inl a : X ⊕ Y)} : Set Y) = ∅ := by ext; simp
    rw [h1, h2]
    exact ⟨isClosed_singleton, isClosed_empty⟩
  · have h1 : (Sum.inl ⁻¹' {(Sum.inr a : X ⊕ Y)} : Set X) = ∅ := by ext; simp
    have h2 : (Sum.inr ⁻¹' {(Sum.inr a : X ⊕ Y)} : Set Y) = {a} := by ext; simp
    rw [h1, h2]
    exact ⟨isClosed_empty, isClosed_singleton⟩
