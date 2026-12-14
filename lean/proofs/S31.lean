import Mathlib

theorem mda_s31 (X : Type*) [TopologicalSpace X] [T2Space X] (s : Set X) (hs : IsClosed s) :
    T2Space s := by
  infer_instance
