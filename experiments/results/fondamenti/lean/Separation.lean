-- Lean 4.19.0, core only. We write open sets as predicates.
-- All statements are about an arbitrary carrier X, including the empty type.
namespace MDA
universe u

structure Space (X : Type u) where
  opens : (X → Prop) → Prop
  empty : opens (fun _ => False)
  total : opens (fun _ => True)
  inter : ∀ U V, opens U → opens V → opens (fun x => U x ∧ V x)
  unions : ∀ F : (X → Prop) → Prop, (∀ U, F U → opens U) →
    opens (fun y => ∃ U, F U ∧ U y)

variable {X : Type u} (s : Space X)

def T2 : Prop :=
  ∀ x y : X, x ≠ y → ∃ U V, s.opens U ∧ s.opens V ∧ U x ∧ V y ∧
    ∀ z, ¬(U z ∧ V z)

def T1 : Prop := ∀ x : X, s.opens (fun y => y ≠ x)

def Discrete : Prop := ∀ U : X → Prop, s.opens U

-- A union of open neighbourhoods covering exactly the points satisfying P.
theorem open_of_local (P : X → Prop)
    (h : ∀ x, P x → ∃ U, s.opens U ∧ U x ∧ ∀ z, U z → P z) : s.opens P := by
  let F : (X → Prop) → Prop := fun U => s.opens U ∧ ∀ z, U z → P z
  have he : (fun y => ∃ U, F U ∧ U y) = P := by
    funext y
    apply propext
    constructor
    · rintro ⟨U, hU, hy⟩
      exact hU.2 y hy
    · intro hy
      obtain ⟨U, hO, hu, hs⟩ := h y hy
      exact ⟨U, ⟨hO, hs⟩, hu⟩
  rw [← he]
  exact s.unions F (fun _ e => e.1)

theorem hausdorff_t1 (h : T2 s) : T1 s := by
  intro x
  apply open_of_local s
  intro y hy
  obtain ⟨U, V, hu, _, u, v, dis⟩ := h y x hy
  exact ⟨U, hu, u, fun z hz e => dis x ⟨e ▸ hz, v⟩⟩

-- The M8 variation chooses U before y. Guarded form: U x when y ≠ x.
def FixedLeft : Prop :=
  ∀ x : X, ∃ U, s.opens U ∧ ∀ y : X, ∃ V, s.opens V ∧
    (x ≠ y → U x ∧ V y ∧ ∀ z, ¬(U z ∧ V z))

theorem fixedLeft_iff_discrete : FixedLeft s ↔ Discrete s := by
  classical
  constructor
  · intro h A
    apply open_of_local s
    intro x hx
    by_cases hn : ∃ y : X, x ≠ y
    · obtain ⟨U, hu, sep⟩ := h x
      obtain ⟨y, hy⟩ := hn
      obtain ⟨_, _, hxy⟩ := sep y
      refine ⟨U, hu, (hxy hy).1, ?_⟩
      intro z hz
      by_cases e : x = z
      · exact e ▸ hx
      · obtain ⟨_, _, h'⟩ := sep z
        exact False.elim ((h' e).2.2 z ⟨hz, (h' e).2.1⟩)
    · refine ⟨fun _ => True, s.total, trivial, ?_⟩
      intro z _
      have e : x = z := Classical.byContradiction (fun hne => hn ⟨z, hne⟩)
      exact e ▸ hx
  · intro h x
    refine ⟨fun z => z = x, h _, ?_⟩
    intro y
    refine ⟨fun z => z = y, h _, ?_⟩
    intro hne
    exact ⟨rfl, rfl, fun _ hz => hne (hz.1.symm.trans hz.2)⟩

-- T_D: each singleton is the intersection of an open and a closed set.
def TD : Prop :=
  ∀ x : X, ∃ U W, s.opens U ∧ s.opens W ∧ ∀ z, (U z ∧ ¬W z) ↔ z = x

def OneEarly : Prop :=
  ∀ x : X, ∃ U, s.opens U ∧ ∀ y : X, ∃ V, s.opens V ∧
    (x ≠ y → U x ∧ V y ∧ (¬U y ∨ ¬V x))

theorem oneEarly_iff_TD : OneEarly s ↔ TD s := by
  classical
  constructor
  · intro h x
    obtain ⟨U, hu, sep⟩ := h x
    by_cases hn : ∃ y : X, x ≠ y
    · obtain ⟨y, hy⟩ := hn
      obtain ⟨_, _, hxy⟩ := sep y
      let F : (X → Prop) → Prop := fun V => s.opens V ∧ ¬V x
      refine ⟨U, _, hu, s.unions F (fun _ e => e.1), ?_⟩
      intro z
      constructor
      · rintro ⟨hz, hw⟩
        by_cases e : x = z
        · exact e.symm
        · obtain ⟨V, hv, hs⟩ := sep z
          have nv := (hs e).2.2.resolve_left (fun g => g hz)
          exact False.elim (hw ⟨V, ⟨hv, nv⟩, (hs e).2.1⟩)
      · intro e
        subst z
        refine ⟨(hxy hy).1, ?_⟩
        rintro ⟨_, hf, hv⟩
        exact hf.2 hv
    · refine ⟨_, _, s.total, s.empty, ?_⟩
      intro z
      exact ⟨fun _ => (Classical.byContradiction (fun hne => hn ⟨z, hne⟩) : x = z).symm,
        fun _ => ⟨trivial, id⟩⟩
  · intro h x
    obtain ⟨U, W, hu, hw, eq⟩ := h x
    have hx := (eq x).2 rfl
    refine ⟨U, hu, ?_⟩
    intro y
    by_cases hy : U y
    · refine ⟨W, hw, ?_⟩
      intro hne
      have wy : W y := Classical.byContradiction (fun g => hne ((eq y).1 ⟨hy,g⟩).symm)
      exact ⟨hx.1, wy, Or.inr hx.2⟩
    · exact ⟨_, s.total, fun _ => ⟨hx.1, trivial, Or.inl hy⟩⟩

def THalf : Prop :=
  ∀ x : X, s.opens (fun z => z = x) ∨ s.opens (fun z => z ≠ x)

def BothEarly : Prop :=
  ∀ x : X, ∃ U V, s.opens U ∧ s.opens V ∧
    ∀ y, x ≠ y → U x ∧ V y ∧ (¬U y ∨ ¬V x)

theorem bothEarly_iff_THalf : BothEarly s ↔ THalf s := by
  classical
  constructor
  · intro h x
    obtain ⟨U, V, hu, hv, sep⟩ := h x
    by_cases hn : ∃ y : X, x ≠ y
    · obtain ⟨y, hy⟩ := hn
      by_cases vx : V x
      · left
        have eq : U = (fun z => z = x) := by
          funext z
          apply propext
          constructor
          · intro hz
            exact Classical.byContradiction (fun g =>
              ((sep z (Ne.symm g)).2.2.elim (fun f => f hz) (fun f => f vx)))
          · intro e
            subst z
            exact (sep y hy).1
        exact eq ▸ hu
      · right
        have eq : V = (fun z => z ≠ x) := by
          funext z
          exact propext ⟨fun hz e => vx (e ▸ hz), fun e => (sep z (Ne.symm e)).2.1⟩
        exact eq ▸ hv
    · left
      apply open_of_local s
      intro _ _
      exact ⟨_, s.total, trivial, fun z _ =>
        (Classical.byContradiction (fun hne => hn ⟨z,hne⟩) : x = z).symm⟩
  · intro h x
    rcases h x with ho | hc
    · exact ⟨_, _, ho, s.total, fun _ e => ⟨rfl, trivial, Or.inl (Ne.symm e)⟩⟩
    · exact ⟨_, _, s.total, hc, fun _ e => ⟨trivial, Ne.symm e, Or.inr (fun g => g rfl)⟩⟩

#print axioms bothEarly_iff_THalf
#print axioms hausdorff_t1
#print axioms fixedLeft_iff_discrete
#print axioms oneEarly_iff_TD
end MDA
