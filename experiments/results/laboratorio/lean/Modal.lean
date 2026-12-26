import Discovery

/- The searcher can submit proofs of local entailments. The passage from
   local entailment to interior is valid on every space, including ∅. -/
namespace MDA.Modal
open Discovery
universe u
variable {X : Type u} (s : Space X)

theorem openTest (A : X → Prop) :
    s.opens A ↔ ∀ x, A x → I s A x :=
  ⟨fun h x => ((openFixed s A).mp h x).mp,
   fun h => (openFixed s A).mpr fun x => ⟨h x, iSub s A x⟩⟩

theorem dualBox (A : X → Prop) :
    K s A = (fun x => ¬ I s (fun y => ¬ A y) x) := by
  funext x
  apply propext
  constructor
  · intro h
    rintro ⟨U,hu,sub,hx⟩
    obtain ⟨y,hy,ha⟩ := h U hu hx
    exact sub y hy ha
  · intro h U hu hx
    apply Classical.byContradiction
    intro hn
    exact h ⟨U,hu,fun j hj ha => hn ⟨j,hj,ha⟩,hx⟩

theorem lift {U A : X → Prop} (hu : s.opens U) (le : ∀ x, U x → A x) :
    ∀ x, U x → I s A x := fun _ h => ⟨U,hu,le,h⟩

-- A finite certificate uses the topology of upward closed sets of a preorder.
structure Frame (X : Type u) where
  rel : X → X → Prop
  refl : ∀ x, rel x x
  trans : ∀ x y z, rel x y → rel y z → rel x z

namespace Frame
variable (f : Frame X)
def space : Space X where
  opens A := ∀ x y, f.rel x y → A x → A y
  empty := fun _ _ _ a => a
  total := fun _ _ _ _ => trivial
  inter := fun _ _ u v x y r h => ⟨u x y r h.1,v x y r h.2⟩
  unions := by
    rintro F h x y r ⟨U,hu,hx⟩
    exact ⟨U,hu,h U hu x y r hx⟩

theorem evalI (A : X → Prop) :
    I f.space A = fun x => ∀ y, f.rel x y → A y := by
  funext x
  apply propext
  constructor
  · rintro ⟨U,hU,sub,hx⟩ y r
    exact sub y (hU x y r hx)
  · intro h
    exact ⟨f.rel x,fun a b r ha => f.trans x a b ha r,h,f.refl x⟩

theorem evalK (A : X → Prop) :
    K f.space A = fun x => ∃ y, f.rel x y ∧ A y := by
  funext x
  apply propext
  constructor
  · intro h
    exact h (f.rel x) (fun a b r ha => f.trans x a b ha r) (f.refl x)
  · rintro ⟨y,r,hy⟩ U hu hx
    exact ⟨y,hu x y r hx,hy⟩

theorem evalOpen (A : X → Prop) :
    f.space.opens A ↔ ∀ x y, f.rel x y → A x → A y := Iff.rfl
end Frame

#print axioms openTest
#print axioms dualBox
#print axioms lift
#print axioms Frame.evalI
#print axioms Frame.evalK
#print axioms Frame.evalOpen
end MDA.Modal
