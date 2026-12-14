import Mathlib

theorem mda_s33 (X : Type*) [TopologicalSpace X] [RegularSpace X] (s : Set X) (hs : IsOpen s) :
    RegularSpace s := by
  infer_instance
