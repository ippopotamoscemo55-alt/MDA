-- Implications of local edits. No inhabited carrier or separation assumptions.
namespace MDA.Moves
variable {X Y : Type} {P Q R : Prop}

theorem swap (r : X → Y → Prop) :
    (∃ y, ∀ x, r x y) → ∀ x, ∃ y, r x y := by
  rintro ⟨y,h⟩ x
  exact ⟨y,h x⟩

theorem antecedent (h : P → Q) : (Q → R) → (P → R) :=
  fun k p => k (h p)

theorem negative (h : P → Q) : ¬Q → ¬P := fun nq p => nq (h p)

theorem restrictAll (A B p : X → Prop) (sub : ∀ x, A x → B x) :
    (∀ x, B x → p x) → ∀ x, A x → p x :=
  fun h x hx => h x (sub x hx)

theorem restrictEx (A B p : X → Prop) (sub : ∀ x, A x → B x) :
    (∃ x, A x ∧ p x) → ∃ x, B x ∧ p x := by
  rintro ⟨x,hx,hp⟩
  exact ⟨x,sub x hx,hp⟩

theorem enlargeDisjoint (A B C : X → Prop) (sub : ∀ x, A x → B x) :
    (∀ x, ¬(B x ∧ C x)) → ∀ x, ¬(A x ∧ C x) :=
  fun h x hx => h x ⟨sub x hx.1,hx.2⟩

theorem emptyObstruction : ¬ ((∀ _ : Empty, True) → ∃ _ : Empty, True) := by
  intro h
  obtain ⟨x,_⟩ := h (fun _ => trivial)
  exact nomatch x

#print axioms swap
#print axioms antecedent
#print axioms negative
#print axioms restrictAll
#print axioms restrictEx
#print axioms enlargeDisjoint
#print axioms emptyObstruction
end MDA.Moves
