import Mathlib

theorem mda_s47 (X : Type*) [TopologicalSpace X] [DiscreteTopology X] (s : Set X) (hs : IsClosed s) :
    DiscreteTopology s := by
  infer_instance
