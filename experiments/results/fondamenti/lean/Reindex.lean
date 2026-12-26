/- A law is indexed by the assignments of its variables. An assignment can
   itself be a dependent tuple, a structure, or empty. No topology assumed. -/
namespace MDA.Reindex
universe u v w
variable {X : Sort u} {Y : Sort v} {Z : Sort w}
variable {P : X → Prop} {Q : Y → Prop} {R : Z → Prop}

structure Reduction (P : X → Prop) (Q : Y → Prop) where
  subst : Y → X
  step : ∀ y, P (subst y) → Q y

def Reduction.comp (f : Reduction P Q) (g : Reduction Q R) : Reduction P R :=
  ⟨fun z => f.subst (g.subst z), fun z h => g.step z (f.step _ h)⟩

theorem sound (f : Reduction P Q) (h : ∀ x, P x) : ∀ y, Q y :=
  fun y => f.step y (h _)

theorem refuteAt (f : Reduction P Q) (y : Y) (h : ¬ Q y) : ¬ P (f.subst y) :=
  fun a => h (f.step y a)

theorem chain (f : Reduction P Q) (g : Reduction Q R) (h : ∀ x, P x) : ∀ z, R z :=
  sound (f.comp g) h

theorem pair {A : Type u} {B : Type v} {L : A → A → Prop} {M : B → B → Prop}
    (f g : B → B → A) (h : ∀ a : A, True → ∀ b : A, True → L a b)
    (step : ∀ x y, L (f x y) (g x y) → M x y) :
    ∀ x : B, True → ∀ y : B, True → M x y := by
  let r : Reduction (fun a : A × A => L a.1 a.2) (fun b : B × B => M b.1 b.2) :=
    ⟨fun z => (f z.1 z.2, g z.1 z.2), fun z => step z.1 z.2⟩
  exact fun x _ y _ => sound r (fun z => h z.1 trivial z.2 trivial) (x,y)

theorem restrictDomain {D : X → Prop} (f : X → X)
    (ok : ∀ x, D (f x)) (recover : ∀ x, P (f x) → P x) :
    (∀ x, P x) ↔ ∀ x, D x → P x :=
  ⟨fun h x _ => h x, fun h x => recover x (h _ (ok x))⟩

#print axioms sound
#print axioms refuteAt
#print axioms chain
#print axioms pair
#print axioms restrictDomain
end MDA.Reindex
