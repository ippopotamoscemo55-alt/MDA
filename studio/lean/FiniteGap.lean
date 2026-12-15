import General

/- A finite search cannot decide all implications, even with no size bound. -/
namespace MDA.FiniteGap
open MDA.Core MDA.General
universe u
variable {X : Type u} (s : Space X)

def Enumerated (X : Type u) : Prop := ∃ xs : List X, ∀ x, x ∈ xs

theorem finiteDiscrete (xs : List X) (cover : ∀ x, x ∈ xs) (t : T1 s) : Discrete s := by
  classical
  intro U
  have aux : ∀ l : List X, s.opens (fun x => x ∈ l → U x) := by
    intro l
    induction l with
    | nil => simpa using s.total
    | cons a l ih =>
      by_cases ha : U a
      · have eq : (fun x => x ∈ a :: l → U x) = (fun x => x ∈ l → U x) := by
          funext x
          simp only [List.mem_cons]
          exact propext ⟨fun h hx => h (.inr hx), fun h hx =>
            hx.elim (fun e => e.symm ▸ ha) h⟩
        rw [eq]; exact ih
      · have eq : (fun x => x ∈ a :: l → U x) = (fun x => x ≠ a ∧ (x ∈ l → U x)) := by
          funext x
          simp only [List.mem_cons]
          apply propext
          constructor
          · exact fun h => ⟨fun e => ha (e ▸ h (.inl e)), fun hx => h (.inr hx)⟩
          · exact fun h hx => hx.elim (fun e => (h.1 e).elim) h.2
        rw [eq]; exact s.inter _ _ (t a) ih
  simpa [cover] using aux xs

theorem discreteHausdorff (h : Discrete s) : T2 s := by
  intro x y ne
  exact ⟨_,_,h (fun z => z = x),h (fun z => z = y),rfl,rfl,
    fun z v => ne (v.1.symm.trans v.2)⟩

def Gap (p : Formula) : Prop :=
  (∀ {Y : Type u} (m : Space Y), Enumerated Y → satisfies m t1 → satisfies m p) ∧
  satisfies cofinite t1 ∧ ¬ satisfies cofinite p

theorem discGap : Gap.{u} discrete := by
  refine ⟨?_, infinite_counterexample.1, infinite_counterexample.2.1⟩
  rintro Y m ⟨l,h⟩ ht
  exact (discrete_spec m).mpr (finiteDiscrete m l h ((t1_spec m).mp ht))

theorem t2Gap : Gap.{u} t2 := by
  refine ⟨?_, infinite_counterexample.1, infinite_counterexample.2.2⟩
  rintro Y m ⟨l,h⟩ ht
  exact (t2_spec m).mpr (discreteHausdorff m (finiteDiscrete m l h ((t1_spec m).mp ht)))

variable {p q : Formula}
def openPoints : Formula := .univ "x" .X (.atom (.opened (.sing "x")))

theorem points_spec : satisfies s openPoints ↔ ∀ x : X, s.opens (fun y => y = x) := by
  rw [satisfies, and_iff_right (by decide)]
  simp [openPoints, holds, allowed, extend, atom, denote, update, eq_comm]
  exact Iff.rfl

theorem pointsGap : Gap.{u} openPoints := by
  refine ⟨?_, infinite_counterexample.1, ?_⟩
  · rintro Y m ⟨l,h⟩ ht
    exact (points_spec m).mpr (fun x => finiteDiscrete m l h ((t1_spec m).mp ht) _)
  · intro ht
    exact Cofinite.notOpenSingle 0 ((points_spec cofinite).mp ht 0)

#print axioms pointsGap
theorem both (a : Gap.{u} p) (b : Gap.{u} q) : Gap.{u} (.conj p q) := by
  refine ⟨?_, a.2.1, ?_⟩
  · intro Y m hf ht
    obtain ⟨hp,vp⟩ := a.1 m hf ht
    obtain ⟨hq,vq⟩ := b.1 m hf ht
    exact ⟨by simp [Formula.ok,hp,hq],vp,vq⟩
  · rintro ⟨ok,hp,_⟩
    exact a.2.2 ⟨by simp [Formula.ok] at ok; exact ok.1,hp⟩

theorem either (a : Gap.{u} p) (b : Gap.{u} q) : Gap.{u} (.disj p q) := by
  refine ⟨?_, a.2.1, ?_⟩
  · intro Y m hf ht
    obtain ⟨hp,vp⟩ := a.1 m hf ht
    have hq := (b.1 m hf ht).1
    exact ⟨by simp [Formula.ok,hp,hq], Or.inl vp⟩
  · rintro ⟨ok,h⟩
    simp [Formula.ok] at ok
    exact h.elim (fun hp => a.2.2 ⟨ok.1,hp⟩) (fun hq => b.2.2 ⟨ok.2,hq⟩)

#print axioms discGap
#print axioms t2Gap
#print axioms both
#print axioms either
end MDA.FiniteGap
