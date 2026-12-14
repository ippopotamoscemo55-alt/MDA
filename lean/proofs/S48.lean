import Mathlib

theorem mda_s48 (X : Type*) [TopologicalSpace X] [DiscreteTopology X] (r : Setoid X) :
    DiscreteTopology (Quotient r) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun q => ?_
  show IsOpen (Quotient.mk r ⁻¹' {q})
  exact isOpen_discrete _
