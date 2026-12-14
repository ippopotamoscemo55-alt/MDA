import Mathlib

theorem mda_s45 (X : Type*) [TopologicalSpace X] [DiscreteTopology X] (s : Set X) :
    DiscreteTopology s := by
  infer_instance
