import Mathlib

theorem mda_s32 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] :
    T2Space (X ⊕ Y) := by
  infer_instance
