import Mathlib

theorem mda_s39 (X : Type*) [TopologicalSpace X] [NormalSpace X] (s : Set X) (hs : IsClosed s) :
    NormalSpace s := by
  exact hs.isClosedEmbedding_subtypeVal.normalSpace
