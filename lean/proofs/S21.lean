import Mathlib

theorem mda_s21 (X : Type*) [TopologicalSpace X] [T0Space X] (s : Set X) (hs : IsOpen s) :
    T0Space s := by
  infer_instance
