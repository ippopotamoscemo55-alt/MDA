import Mathlib

/-- Spazio indiscreto: gli unici aperti sono ∅ e X. -/
class MdaIndiscrete (X : Type*) [TopologicalSpace X] : Prop where
  isOpen_trivial : ∀ s : Set X, IsOpen s → s = ∅ ∨ s = Set.univ

theorem mda_s55 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [MdaIndiscrete X] [MdaIndiscrete Y] :
    MdaIndiscrete (X × Y) := by
  refine ⟨fun s hs => ?_⟩
  by_cases hne : s = ∅
  · exact Or.inl hne
  right
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := isOpen_prod_iff.mp hs p.1 p.2 hp
  have hU' : U = Set.univ := (MdaIndiscrete.isOpen_trivial U hU).resolve_left (by
    intro h; rw [h] at hpU; simp at hpU)
  have hV' : V = Set.univ := (MdaIndiscrete.isOpen_trivial V hV).resolve_left (by
    intro h; rw [h] at hpV; simp at hpV)
  subst hU' hV'
  exact Set.eq_univ_of_forall fun q => hUV ⟨Set.mem_univ _, Set.mem_univ _⟩
