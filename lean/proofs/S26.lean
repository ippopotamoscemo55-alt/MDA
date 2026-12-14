import Mathlib

theorem mda_s26 (X : Type*) [TopologicalSpace X] [T1Space X] (s : Set X) (hs : IsOpen s) :
    T1Space s := by
  infer_instance
