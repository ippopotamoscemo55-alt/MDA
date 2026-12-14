-- Predicate semantics for the singleton / closure fragment of MDA/1.
namespace Fragment
variable {X : Type} (opens : (X → Prop) → Prop)
inductive SetTerm (X : Type) where
  | atom (A : X → Prop)
  | sing (x : X)
  | cl (a : SetTerm X)
def denote : SetTerm X → X → Prop
  | .atom A => A
  | .sing y => fun x => x = y
  | .cl a => fun x => ∀ U, opens U → U x → ∃ y, U y ∧ denote a y

theorem mem_sing (x y : X) : denote opens (.sing y) x ↔ x = y := Iff.rfl
theorem mem_cl_sing (x y : X) :
    denote opens (.cl (.sing y)) x ↔ ∀ U, opens U → U x → U y := by
  constructor
  · intro h U ho hx
    obtain ⟨z, hz, he⟩ := h U ho hx
    exact (mem_sing opens z y).mp he ▸ hz
  · intro h U ho hx
    exact ⟨y, h U ho hx, rfl⟩
#print axioms mem_sing
#print axioms mem_cl_sing
end Fragment
