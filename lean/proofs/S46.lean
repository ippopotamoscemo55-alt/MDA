import Mathlib

theorem mda_s46 (X : Type*) [TopologicalSpace X] [DiscreteTopology X] (s : Set X) (hs : IsOpen s) :
    DiscreteTopology s := by
  infer_instance
