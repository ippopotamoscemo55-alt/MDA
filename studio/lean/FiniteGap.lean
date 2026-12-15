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

-- A change S → C in the discrete axiom preserves the finite/infinite obstruction.
def closedAreOpen : Formula := .univ "A" .C (.atom (.opened (.var "A")))
def openAreClosed : Formula := .univ "A" .O (.atom (.closed (.var "A")))
def allClosed : Formula := .univ "A" .S (.atom (.closed (.var "A")))

theorem closedGap : Gap.{u} closedAreOpen := by
  refine ⟨?_, infinite_counterexample.1, ?_⟩
  · rintro Y m ⟨l,h⟩ ht
    refine ⟨by decide,?_⟩
    simp only [closedAreOpen, holds, allowed, atom, denote, extend, update, if_true]
    exact fun U _ => finiteDiscrete m l h ((t1_spec m).mp ht) U
  · intro ht
    have hh := ht.2
    simp only [closedAreOpen, holds, allowed, atom, denote, extend, update, if_true] at hh
    exact Cofinite.notOpenSingle 0 (hh (fun i => i = 0) (Cofinite.closedSingle 0))

theorem openGap : Gap.{u} openAreClosed := by
  refine ⟨?_, infinite_counterexample.1, ?_⟩
  · rintro Y m ⟨l,h⟩ ht
    refine ⟨by decide,?_⟩
    simp only [openAreClosed, holds, allowed, atom, denote, extend, update, if_true]
    exact fun U _ => finiteDiscrete m l h ((t1_spec m).mp ht) (fun i => ¬ U i)
  · intro ht
    have hh := ht.2
    simp only [openAreClosed, holds, allowed, atom, denote, extend, update, if_true] at hh
    have bad : Cofinite.IsOpen (fun n => ¬ ¬ n = 0) :=
      hh (fun i => ¬ i = 0) (Cofinite.closedSingle 0)
    exact Cofinite.notOpenSingle 0 (by simpa using bad)

theorem allClosedGap : Gap.{u} allClosed := by
  refine ⟨?_, infinite_counterexample.1, ?_⟩
  · rintro Y m ⟨l,h⟩ ht
    refine ⟨by decide,?_⟩
    simp only [allClosed, holds, allowed, atom, denote, extend, update, if_true]
    exact fun U _ => finiteDiscrete m l h ((t1_spec m).mp ht) (fun i => ¬ U i)
  · intro ht
    apply openGap.{u}.2.2
    refine ⟨by decide,?_⟩
    exact fun U _ => ht.2 U trivial

#print axioms closedGap
#print axioms openGap
#print axioms allClosedGap

/-- The four displayed formulas belong to exactly two equivalence classes. -/
theorem disc_iff_closed : satisfies s discrete ↔ satisfies s allClosed := by
  rw [discrete_spec, satisfies, and_iff_right (by decide)]
  simp only [allClosed, holds, allowed, atom, denote, extend, update, if_true]
  constructor
  · exact fun h U _ => h _
  · intro h U
    simpa using h (fun i => ¬ U i) trivial

theorem swap_complements : satisfies s closedAreOpen ↔ satisfies s openAreClosed := by
  rw [satisfies, satisfies, and_iff_right (by decide), and_iff_right (by decide)]
  simp only [closedAreOpen, openAreClosed, holds, allowed, atom, denote, extend, update, if_true]
  constructor
  · intro h U hu
    exact h (fun i => ¬ U i) (by simpa using hu)
  · intro h U hu
    simpa using h (fun i => ¬ U i) hu

def indiscreteTwo : Space Bool where
  opens U := (∀ x, ¬ U x) ∨ (∀ x, U x)
  empty := .inl (fun _ h => h)
  total := .inr (fun _ => trivial)
  inter := by
    rintro U V (a|a) (b|b)
    · exact .inl fun x h => a x h.1
    · exact .inl fun x h => a x h.1
    · exact .inl fun x h => b x h.2
    · exact .inr fun x => ⟨a x,b x⟩
  unions := by
    intro F h
    by_cases ex : ∃ U, F U ∧ ∃ x, U x
    · obtain ⟨U,hu,x,hx⟩ := ex
      have all := (h U hu).resolve_left (fun hn => hn x hx)
      exact .inr fun y => ⟨U,hu,all y⟩
    · left
      rintro x ⟨U,hu,hx⟩
      exact ex ⟨U,hu,x,hx⟩

theorem two_classes :
    satisfies indiscreteTwo openAreClosed ∧ ¬ satisfies indiscreteTwo discrete := by
  constructor
  · refine ⟨by decide,?_⟩
    simp only [openAreClosed, holds, allowed, atom, denote, extend, update, if_true]
    rintro U (h|h)
    · exact .inr h
    · exact .inl fun i hn => hn (h i)
  · intro h
    rcases (discrete_spec _).mp h (fun b => b = true) with no | yes
    · exact no true rfl
    · exact Bool.false_ne_true (yes false)

#print axioms disc_iff_closed
#print axioms swap_complements
#print axioms two_classes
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

/-- No finite countermodel, even outside the catalog. -/
theorem infiniteOfFailure (h : Gap.{u} p) (ht : satisfies s t1)
    (hf : ¬ satisfies s p) : ¬ Enumerated X :=
  fun cover => hf (h.1 s cover ht)

def splitOpens : Formula := (.imp (.exist "x" .X (.exist "y" .X (.neg (.atom (.eq "x" "y"))))) (.exist "U" .O (.exist "V" .O (.conj (.exist "x" .X (.atom (.mem "x" (.var "U")))) (.conj (.exist "y" .X (.atom (.mem "y" (.var "V")))) (.atom (.disj (.var "U") (.var "V"))))))))

theorem split_spec : satisfies s splitOpens ↔
    ((∃ x y : X, x ≠ y) → ∃ U V, s.opens U ∧ s.opens V ∧
      (∃ x, U x) ∧ (∃ y, V y) ∧ ∀ z, ¬ (U z ∧ V z)) := by
  rw [satisfies, and_iff_right (by decide : splitOpens.ok (fun _ => none) = true)]
  simp [splitOpens, holds, allowed, atom, denote, extend, update, Value, Ne]

theorem splitGap : Gap.{u} splitOpens := by
  refine ⟨?_, infinite_counterexample.1, ?_⟩
  · intro Y m hf ht
    apply (split_spec m).mpr
    rintro ⟨x,y,hne⟩
    obtain ⟨U,V,hu,hv,hx,hy,hdis⟩ := (t2_spec m).mp (t2Gap.1 m hf ht) x y hne
    exact ⟨U,V,hu,hv,⟨x,hx⟩,⟨y,hy⟩,hdis⟩
  · intro h
    obtain ⟨U,V,hu,hv,⟨x,hx⟩,⟨y,hy⟩,hd⟩ :=
      (split_spec cofinite).mp h ⟨0,1,by decide⟩
    rcases hu with empty | ⟨k,hk⟩
    · exact empty x hx
    rcases hv with empty | ⟨l,hl⟩
    · exact empty y hy
    exact hd (max k l) ⟨hk _ (by omega), hl _ (by omega)⟩

#print axioms infiniteOfFailure
#print axioms splitGap

theorem hyperconnectedInfinite (ht : T1 s) (pair : ∃ x y : X, x ≠ y)
    (meet : ∀ U V, s.opens U → s.opens V → (∃ x, U x) → (∃ y, V y) →
      ∃ z, U z ∧ V z) : ¬ Enumerated X := by
  apply infiniteOfFailure s splitGap ((t1_spec s).mpr ht)
  intro h
  obtain ⟨U,V,hu,hv,nu,nv,hd⟩ := (split_spec s).mp h pair
  obtain ⟨z,hz⟩ := meet U V hu hv nu nv
  exact hd z hz

#print axioms hyperconnectedInfinite
end MDA.FiniteGap
