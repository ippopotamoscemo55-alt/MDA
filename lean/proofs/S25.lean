import Mathlib

theorem mda_s25 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [T0Space X] [T0Space Y] :
    T0Space (X ⊕ Y) := by
  rw [t0Space_iff_exists_isOpen_xor_mem]
  rintro (a | a) (b | b) hne
  · obtain ⟨U, hU, h⟩ := exists_isOpen_xor_mem (fun h => hne (congrArg Sum.inl h))
    exact ⟨Sum.inl '' U, isOpenMap_inl U hU, by simpa using h⟩
  · exact ⟨Set.range Sum.inl, isOpen_range_inl, by simp⟩
  · exact ⟨Set.range Sum.inl, isOpen_range_inl, by simp⟩
  · obtain ⟨U, hU, h⟩ := exists_isOpen_xor_mem (fun h => hne (congrArg Sum.inr h))
    exact ⟨Sum.inr '' U, isOpenMap_inr U hU, by simpa using h⟩
