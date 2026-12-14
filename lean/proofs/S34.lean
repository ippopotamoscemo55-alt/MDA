import Mathlib

theorem mda_s34 (X : Type*) [TopologicalSpace X] [RegularSpace X] (s : Set X) (hs : IsClosed s) :
    RegularSpace s := by
  infer_instance
