import Mathlib

theorem mda_s30 (X : Type*) [TopologicalSpace X] [T2Space X] (s : Set X) (hs : IsOpen s) :
    T2Space s := by
  infer_instance
