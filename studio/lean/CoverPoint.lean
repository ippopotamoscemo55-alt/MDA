import General
namespace MDA.CoverPoint
open Core General
universe u
def cover : Formula := (.conj (.exist "z" .X (.atom (.eq "z" "z"))) (.univ "B" .F (.imp (.conj (.univ "A" .S (.imp (.atom (.member (.var "A") "B")) (.atom (.opened (.var "A"))))) (.univ "x" .X (.atom (.mem "x" (.unionF "B"))))) (.exist "U" .O (.conj (.atom (.member (.var "U") "B")) (.univ "y" .X (.atom (.mem "y" (.var "U")))))))))
theorem coverText : cover.text = "(and (ex z X (eq z z)) (all B F (imp (and (all A S (imp (@member A B) (open A))) (all x X (in x (@union B)))) (ex U O (and (@member U B) (all y X (in y U)))))))" := rfl
def point : Formula := (.exist "x" .X (.univ "U" .O (.imp (.atom (.mem "x" (.var "U"))) (.univ "y" .X (.atom (.mem "y" (.var "U")))))))
theorem pointText : point.text = "(ex x X (all U O (imp (in x U) (all y X (in y U)))))" := rfl

variable {X : Type u} (s : MDA.Space X)
def One : Prop :=
  (∃ _ : X, True) ∧ ∀ F : (X → Prop) → Prop,
    ((∀ A, F A → s.opens A) ∧ (∀ x, ∃ U, F U ∧ U x)) →
      ∃ U, s.opens U ∧ F U ∧ ∀ y, U y

def Center : Prop := ∃ x : X, ∀ U, s.opens U → U x → ∀ y, U y

theorem coverSpec : satisfies s cover ↔ One s := by
  rw [satisfies, and_iff_right (by decide)]
  simp [cover, holds, atom, allowed, Value, extend, update, initial, denote, One]

theorem pointSpec : satisfies s point ↔ Center s := by
  rw [satisfies, and_iff_right (by decide)]
  simp [point, holds, atom, allowed, Value, extend, update, initial, denote, Center]

-- If every point belongs to a proper open, all proper opens form a bad cover.
theorem reduce : One s ↔ Center s := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    let F : (X → Prop) → Prop := fun U => s.opens U ∧ ¬ ∀ y, U y
    have covers : ∀ x : X, ∃ U, F U ∧ U x := by
      intro x
      apply Classical.byContradiction
      intro miss
      apply hn
      refine ⟨x,?_⟩
      intro U hu hx
      exact Classical.byContradiction (fun n => miss ⟨U,⟨hu,n⟩,hx⟩)
    obtain ⟨_,_,p,full⟩ := h.2 F ⟨fun _ hU => hU.1,covers⟩
    exact p.2 full
  · rintro ⟨x,hx⟩
    refine ⟨⟨x,trivial⟩,?_⟩
    intro F h
    obtain ⟨U,hu,hux⟩ := h.2 x
    exact ⟨U,h.1 U hu,hu,hx U (h.1 U hu) hux⟩

theorem equivalent : satisfies s cover ↔ satisfies s point :=
  (coverSpec s).trans ((reduce s).trans (pointSpec s).symm)
#print axioms equivalent
end MDA.CoverPoint

namespace MDA.CoverPoint
variable {X : Type u} (s : Space X)

def ClosedCenter : Prop :=
  ∃ x : X, ∀ U : X → Prop, s.opens (fun y => ¬ U y) → ¬ U x → ∀ y, ¬ U y

theorem closedSpec : General.satisfies s cover ↔ ClosedCenter s := by
  rw [coverSpec, reduce]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,fun U hu => h _ hu⟩
  · rintro ⟨x,h⟩
    refine ⟨x,?_⟩
    intro U hu hx y
    have hh := h (fun i => ¬ U i) (by simpa) (by simpa) y
    simpa using hh
#print axioms closedSpec
end MDA.CoverPoint
