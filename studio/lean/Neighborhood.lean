-- Abstract meaning of the two finite implementations of interior.
-- N x is a least open neighbourhood of x. No finiteness assumption is needed
-- once N is supplied, so this also covers Alexandrov spaces.
namespace MDA.Neighborhood
variable {X : Type} (O : (X → Prop) → Prop) (N : X → X → Prop)
def inside (A : X → Prop) (x : X) :=
  ∃ U, O U ∧ U x ∧ ∀ y, U y → A y
def kernel (A : X → Prop) (x : X) := ∀ y, N x y → A y
def adherent (A : X → Prop) (x : X) :=
  ∀ U, O U → U x → ∃ y, U y ∧ A y

variable (op : ∀ x, O (N x)) (self : ∀ x, N x x)
  (least : ∀ x U, O U → U x → ∀ y, N x y → U y)
include op self least in
theorem interior_correct (A : X → Prop) (x : X) :
    kernel N A x ↔ inside O A x := by
  constructor
  · intro h
    exact ⟨N x, op x, self x, h⟩
  · rintro ⟨U,hu,hx,hs⟩ y hy
    exact hs y (least x U hu hx y hy)

include op self least in
theorem closure_correct (A : X → Prop) (x : X) :
    (¬ kernel N (fun y => ¬ A y) x) ↔ adherent O A x := by
  classical
  rw [interior_correct O N op self least]
  constructor
  · intro h U ho hx
    apply Classical.byContradiction
    intro hn
    exact h ⟨U,ho,hx,fun y hy ha => hn ⟨y,hy,ha⟩⟩
  · intro h
    rintro ⟨U,ho,hx,hs⟩
    obtain ⟨y,hy,ha⟩ := h U ho hx
    exact hs y hy ha

#print axioms interior_correct
#print axioms closure_correct
end MDA.Neighborhood
