import General

/- Algebra of predicates for arbitrary topological spaces, including the empty carrier. -/
namespace MDA.Discovery
open Core General
universe u
variable {X : Type u} (s : MDA.Space X)

theorem small (h : ∀ x y : X, x = y) : Discrete s := by
  intro A
  apply open_of_local s
  intro x hx
  exact ⟨_, s.total, trivial, fun y _ => h x y ▸ hx⟩

theorem allClosed (h : ∀ A : X → Prop, s.opens (fun x => ¬ A x)) : Discrete s := by
  intro A
  simpa using h (fun x => ¬ A x)

theorem dual (h : ∀ A : X → Prop, s.opens (fun x => ¬ A x) → s.opens A) :
    ∀ A, s.opens A → s.opens (fun x => ¬ A x) := by
  intro A ha
  apply h
  simpa

theorem unflip (h : ∀ A, s.opens A → s.opens (fun x => ¬ A x))
    (A : X → Prop) (ha : s.opens (fun x => ¬ A x)) : s.opens A := by
  simpa using h _ ha

variable (A B : X → Prop)
theorem doubleNeg (ha : s.opens A) : s.opens (fun x => ¬ ¬ A x) := by simpa

theorem both (ha : s.opens A) (hb : s.opens B) :
    s.opens (fun x => A x ∨ B x) := by
  apply open_of_local s
  intro x hx
  cases hx with
  | inl h => exact ⟨A, ha, h, fun _ => Or.inl⟩
  | inr h => exact ⟨B, hb, h, fun _ => Or.inr⟩

theorem closedMeet (ha : s.opens (fun x => ¬ A x)) (hb : s.opens (fun x => ¬ B x)) :
    s.opens (fun x => ¬ (A x ∧ B x)) := by
  have e : (fun x => ¬ (A x ∧ B x)) = (fun x => ¬ A x ∨ ¬ B x) := by
    funext x
    apply propext
    by_cases h : A x <;> simp [h]
  rw [e]
  exact both s _ _ ha hb

theorem closedJoin (ha : s.opens (fun x => ¬ A x)) (hb : s.opens (fun x => ¬ B x)) :
    s.opens (fun x => ¬ (A x ∨ B x)) := by
  simpa only [not_or] using s.inter _ _ ha hb

def I (x : X) := ∃ U, s.opens U ∧ (∀ j, U j → A j) ∧ U x
def K (x : X) := ∀ U, s.opens U → U x → ∃ j, U j ∧ A j

theorem interior : s.opens (I s A) := by
  apply open_of_local s
  rintro x ⟨U,hu,hsub,hx⟩
  exact ⟨U,hu,hx,fun _ hy => ⟨U,hu,hsub,hy⟩⟩

theorem closure : s.opens (fun x => ¬ K s A x) := by
  apply open_of_local s
  intro x hx
  have bad : ∃ U, s.opens U ∧ U x ∧ ¬ ∃ j, U j ∧ A j := by
    apply Classical.byContradiction
    intro hn
    apply hx
    intro U hu hux
    exact Classical.byContradiction (fun h => hn ⟨U,hu,hux,h⟩)
  obtain ⟨U,hu,hux,no⟩ := bad
  exact ⟨U,hu,hux,fun _ hy h => no (h U hu hy)⟩

theorem iSub (x : X) (h : I s A x) : A x := by
  obtain ⟨_,_,p,hx⟩ := h
  exact p x hx
theorem kExt (x : X) (h : A x) : K s A x :=
  fun _ _ hx => ⟨x,hx,h⟩
theorem iMono (h : ∀ x, A x → B x) (x : X) (hx : I s A x) : I s B x := by
  obtain ⟨U,hu,p,hux⟩ := hx
  exact ⟨U,hu,fun j hj => h j (p j hj),hux⟩
theorem kMono (h : ∀ x, A x → B x) (x : X) (hx : K s A x) : K s B x := by
  intro U hu hux
  obtain ⟨j,hj,haj⟩ := hx U hu hux
  exact ⟨j,hj,h j haj⟩

theorem iId : I s (I s A) = I s A := by
  funext x
  exact propext ⟨iSub s _ x, fun h => ⟨_,interior s A,fun _ => id,h⟩⟩
theorem kId : K s (K s A) = K s A := by
  funext x
  apply propext
  refine ⟨?_, kExt s _ x⟩
  intro h U hu hx
  obtain ⟨_,hj,hk⟩ := h U hu hx
  exact hk U hu hj

theorem iMeet : I s (fun j => A j ∧ B j) = (fun j => I s A j ∧ I s B j) := by
  funext x
  apply propext
  constructor
  · intro h
    exact ⟨iMono s _ A (fun _ z => z.1) x h, iMono s _ B (fun _ z => z.2) x h⟩
  · rintro ⟨⟨U,hu,p,hx⟩,⟨V,hv,q,hy⟩⟩
    exact ⟨_,s.inter U V hu hv,fun j z => ⟨p j z.1,q j z.2⟩,hx,hy⟩

theorem kJoin : K s (fun j => A j ∨ B j) = (fun j => K s A j ∨ K s B j) := by
  funext x
  apply propext
  constructor
  · intro h
    by_cases ha : K s A x
    · exact Or.inl ha
    right
    intro V hv hx
    apply Classical.byContradiction
    intro no
    apply ha
    intro U hu hy
    obtain ⟨j,⟨hj,hv'⟩,z⟩ := h _ (s.inter U V hu hv) ⟨hy,hx⟩
    exact ⟨j,hj,z.elim id (fun hb => False.elim (no ⟨j,hv',hb⟩))⟩
  · exact Or.rec (kMono s A _ (fun _ => Or.inl) x) (kMono s B _ (fun _ => Or.inr) x)

theorem iDual : I s A = (fun j => ¬ K s (fun y => ¬ A y) j) := by
  funext x
  apply propext
  constructor
  · rintro ⟨U,hu,p,hx⟩ hk
    obtain ⟨j,hj,no⟩ := hk U hu hx
    exact no (p j hj)
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro U hu hx
    apply Classical.byContradiction
    intro nope
    exact hn ⟨U,hu,fun j hj => Classical.byContradiction (fun n => nope ⟨j,hj,n⟩),hx⟩

variable (e : Assignment X) (a b : Term)
theorem dI : denote s e (.interior a) = I s (denote s e a) := rfl
theorem dK : denote s e (.cl a) = K s (denote s e a) := rfl
theorem dV (x : String) : denote s e (.var x) = e.region x := rfl
theorem dN : denote s e (.neg a) = (fun j => ¬ denote s e a j) := rfl
theorem dM : denote s e (.meet a b) = (fun j => denote s e a j ∧ denote s e b j) := rfl
theorem dJ : denote s e (.join a b) = (fun j => denote s e a j ∨ denote s e b j) := rfl
#print axioms small
#print axioms allClosed
#print axioms dual
#print axioms unflip
#print axioms doubleNeg
#print axioms both
#print axioms closedMeet
#print axioms closedJoin
#print axioms interior
#print axioms closure
#print axioms iId
#print axioms kId
#print axioms iMeet
#print axioms kJoin
#print axioms iDual
end MDA.Discovery

namespace MDA.Discovery
universe u
variable {X : Type u} (s : Space X) (A : X → Prop)
theorem kEmpty (h : ∀ i, ¬ A i) (x : X) : K s A x ↔ A x := by
  refine ⟨?_, kExt s A x⟩
  intro hx
  obtain ⟨i,_,hi⟩ := hx _ s.total trivial
  exact False.elim (h i hi)
theorem iFull (h : ∀ i, A i) (x : X) : I s A x ↔ A x :=
  ⟨iSub s A x, fun _ => ⟨_,s.total,fun i _ => h i,trivial⟩⟩
#print axioms kEmpty
#print axioms iFull
end MDA.Discovery

namespace MDA.Discovery
universe u
variable {X : Type u} (s : Space X) (A : X → Prop)
theorem openFixed : s.opens A ↔ ∀ x, A x ↔ I s A x := by
  constructor
  · intro h x
    exact ⟨fun hx => ⟨_,h,fun _ => id,hx⟩,iSub s A x⟩
  · intro h
    have e : A = I s A := funext (fun x => propext (h x))
    rw [e]
    exact interior s A
theorem closedFixed : s.opens (fun x => ¬ A x) ↔ ∀ x, A x ↔ K s A x := by
  constructor
  · intro h x
    refine ⟨kExt s A x, ?_⟩
    intro hx
    apply Classical.byContradiction
    intro hn
    obtain ⟨_,n,a⟩ := hx _ h hn
    exact n a
  · intro h
    have e : A = K s A := funext (fun x => propext (h x))
    rw [e]
    exact closure s A
theorem isolated (x : X) : s.opens (fun y => x = y) ↔ I s (fun y => x = y) x := by
  rw [openFixed]
  constructor
  · exact fun h => (h x).mp rfl
  · intro h y
    exact ⟨fun e => e ▸ h,iSub s _ y⟩
#print axioms openFixed
#print axioms closedFixed
#print axioms isolated
end MDA.Discovery
