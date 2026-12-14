import Mathlib

theorem mda_s50 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X] [DiscreteTopology Y] :
    DiscreteTopology (X ⊕ Y) := by
  infer_instance
