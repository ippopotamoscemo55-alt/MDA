import Mathlib

theorem mda_s27 (X : Type*) [TopologicalSpace X] [T1Space X] (s : Set X) (hs : IsClosed s) :
    T1Space s := by
  infer_instance
