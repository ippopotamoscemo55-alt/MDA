import Modal

namespace MDA.Projection
open Modal Discovery General Core

-- Unbounded depth. The entire inclusion table also determines equality,
-- disjointness and the fixed point tests for open and closed sets.
inductive Expr where
  | input
  | neg (a : Expr)
  | inside (a : Expr)
  | close (a : Expr)
  | meet (a b : Expr)
  | join (a b : Expr)

variable {X Y : Type} (f : Frame X) (g : Frame Y)
def eval (A : Region X) : Expr → Region X
  | .input => A
  | .neg a => fun x => ¬ eval A a x
  | .inside a => I f.space (eval A a)
  | .close a => K f.space (eval A a)
  | .meet a b => fun x => eval A a x ∧ eval A b x
  | .join a b => fun x => eval A a x ∨ eval A b x

def table (A : Region X) (a b : Expr) := ∀ x, eval f A a x → eval f A b x

structure Cover (p : X → Y) : Prop where
  onto : ∀ y, ∃ x, p x = y
  forth : ∀ x z, f.rel x z → g.rel (p x) (p z)
  back : ∀ x y, g.rel (p x) y → ∃ z, f.rel x z ∧ p z = y

variable (p : X → Y) (A : Region X) (D : Region Y)

theorem pull (h : Cover f g p) (e : ∀ x, A x ↔ D (p x)) (a : Expr) :
    ∀ x, eval f A a x ↔ eval g D a (p x) := by
  induction a with
  | input => exact e
  | neg a ha => exact fun x => not_congr (ha x)
  | meet a b ha hb => exact fun x => and_congr (ha x) (hb x)
  | join a b ha hb => exact fun x => or_congr (ha x) (hb x)
  | inside a ha =>
    intro x
    simp only [eval, Frame.evalI]
    constructor
    · intro u y r
      obtain ⟨z,hz,rfl⟩ := h.back x y r
      exact (ha z).mp (u z hz)
    · exact fun u z r => (ha z).mpr (u _ (h.forth x z r))
  | close a ha =>
    intro x
    simp only [eval, Frame.evalK]
    constructor
    · rintro ⟨z,r,hz⟩
      exact ⟨p z,h.forth x z r,(ha z).mp hz⟩
    · rintro ⟨y,r,hy⟩
      obtain ⟨z,hz,rfl⟩ := h.back x y r
      exact ⟨z,hz,(ha z).mpr hy⟩

theorem sameTable (h : Cover f g p) (e : ∀ x, A x ↔ D (p x)) :
    table f A = table g D := by
  funext a b
  apply propext
  constructor
  · intro u y hy
    obtain ⟨x,rfl⟩ := h.onto y
    exact (pull f g p A D h e b x).mp (u x ((pull f g p A D h e a x).mpr hy))
  · exact fun u x hx => (pull f g p A D h e b x).mpr
      (u _ ((pull f g p A D h e a x).mp hx))

def query (t : Formula) (U : Region X) :=
  holds f.space (extend (initial X) "A" .S U) t

def expressible (t : Formula) :=
  ∃ P : (Expr → Expr → Prop) → Prop, ∀ (Z : Type) (k : Frame Z) (U : Region Z),
    query k t U ↔ P (table k U)

theorem obstruction (t : Formula) (h : Cover f g p) (e : ∀ x, A x ↔ D (p x))
    (no : ¬ query f t A) (yes : query g t D) : ¬ expressible t := by
  rintro ⟨P,hP⟩
  apply no
  apply (hP X f A).mpr
  rw [sameTable f g p A D h e]
  exact (hP Y g D).mp yes

#print axioms pull
#print axioms sameTable
#print axioms obstruction
end MDA.Projection
