import Mathlib

theorem mda_s22 (X : Type*) [TopologicalSpace X] [T0Space X] (s : Set X) (hs : IsClosed s) :
    T0Space s := by
  infer_instance
