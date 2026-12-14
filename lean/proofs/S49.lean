import Mathlib

theorem mda_s49 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X] [DiscreteTopology Y] :
    DiscreteTopology (X × Y) := by
  infer_instance
