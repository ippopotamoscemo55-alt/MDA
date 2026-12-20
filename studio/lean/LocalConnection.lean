import General
namespace MDA.LocalConnection
open Core General
universe u
def formula : Formula := (.univ "x" .X (.univ "U" .O (.imp (.atom (.mem "x" (.var "U"))) (.exist "V" .O (.conj (.atom (.mem "x" (.var "V"))) (.conj (.atom (.sub (.var "V") (.var "U"))) (.univ "A" .O (.univ "B" .O (.imp (.conj (.atom (.sub (.var "V") (.join (.var "A") (.var "B")))) (.atom (.disj (.var "V") (.meet (.var "A") (.var "B"))))) (.disj (.atom (.sub (.var "V") (.var "A"))) (.atom (.sub (.var "V") (.var "B")))))))))))))
theorem binding : formula.text = "(all x X (all U O (imp (in x U) (ex V O (and (in x V) (and (sub V U) (all A O (all B O (imp (and (sub V (join A B)) (disj V (meet A B))) (or (sub V A) (sub V B)))))))))))" := rfl

variable {X : Type u} (s : MDA.Space X)
def Joined (V : X → Prop) : Prop :=
  ∀ A, s.opens A → ∀ B, s.opens B →
    ((∀ i, V i → A i ∨ B i) ∧ (∀ i, ¬ (V i ∧ A i ∧ B i))) →
      (∀ i, V i → A i) ∨ (∀ i, V i → B i)
def Local : Prop :=
  ∀ x : X, ∀ U, s.opens U → U x →
    ∃ V, s.opens V ∧ V x ∧ (∀ i, V i → U i) ∧ Joined s V

theorem spec : satisfies s formula ↔ Local s := by
  rw [satisfies, and_iff_right (by decide)]
  simp [formula, holds, atom, allowed, Value, extend, update, initial, denote, Local, Joined]

-- It suffices that each point have a smallest open neighbourhood.
theorem ofSmallest
    (h : ∀ x : X, ∃ V, s.opens V ∧ V x ∧ ∀ U, s.opens U → U x → ∀ y, V y → U y) :
    satisfies s formula := by
  apply (spec s).mpr
  intro x U hu hx
  obtain ⟨V,hv,vx,least⟩ := h x
  refine ⟨V,hv,vx,least U hu hx,?_⟩
  intro A ha B hb hcover
  rcases hcover.1 x vx with ax | bx
  · exact Or.inl (least A ha ax)
  · exact Or.inr (least B hb bx)

-- For each listed point that can be excluded, intersect one excluding open.
theorem shrink (x : X) (xs : List X) :
    ∃ V, s.opens V ∧ V x ∧ ∀ U, s.opens U → U x → ∀ y, y ∈ xs → V y → U y := by
  induction xs with
  | nil => exact ⟨_,s.total,trivial,fun _ _ _ _ hy => by simp at hy⟩
  | cons a xs ih =>
    obtain ⟨V,hv,vx,prev⟩ := ih
    by_cases h : ∃ W, s.opens W ∧ W x ∧ ¬ W a
    · obtain ⟨W,hw,wx,na⟩ := h
      refine ⟨_,s.inter V W hv hw,⟨vx,wx⟩,?_⟩
      intro U hu ux y hy vy
      rcases List.mem_cons.mp hy with rfl | old
      · exact False.elim (na vy.2)
      · exact prev U hu ux y old vy.1
    · refine ⟨V,hv,vx,?_⟩
      intro U hu ux y hy vy
      rcases List.mem_cons.mp hy with rfl | old
      · exact Classical.byContradiction (fun n => h ⟨U,hu,ux,n⟩)
      · exact prev U hu ux y old vy

theorem finite (xs : List X) (complete : ∀ x : X, x ∈ xs) :
    satisfies s formula := by
  apply ofSmallest
  intro x
  obtain ⟨V,hv,vx,p⟩ := shrink s x xs
  exact ⟨V,hv,vx,fun U hu ux y => p U hu ux y (complete y)⟩

-- A convergent sequence with limit 0. Positive integers are isolated.
def TailOpen (U : Nat → Prop) : Prop := U 0 → ∃ k, ∀ n, k ≤ n → U n
def sequence : MDA.Space Nat where
  opens := TailOpen
  empty := by intro h; exact False.elim h
  total := fun _ => ⟨0,fun _ _ => trivial⟩
  inter := by
    intro U V hu hv h
    obtain ⟨k,p⟩ := hu h.1
    obtain ⟨l,q⟩ := hv h.2
    exact ⟨max k l,fun n hn => ⟨p n (by omega),q n (by omega)⟩⟩
  unions := by
    rintro F hf ⟨U,hu,h⟩
    obtain ⟨k,p⟩ := hf U hu h
    exact ⟨k,fun n hn => ⟨U,hu,p n hn⟩⟩

theorem split (V : Nat → Prop) (hv : sequence.opens V) (vx : V 0) :
    ¬ Joined sequence V := by
  obtain ⟨k,p⟩ := hv vx
  let a := k+1
  have va : V a := p a (by unfold a; omega)
  have hA : sequence.opens (fun n => n = a) := by
    intro h
    change 0 = k+1 at h
    omega
  have hB : sequence.opens (fun n => n ≠ a) :=
    fun _ => ⟨a+1,fun n hn => by change n ≠ a; omega⟩
  intro h
  rcases h _ hA _ hB ⟨fun i _ => Classical.em (i = a),fun _ z => z.2.2 z.2.1⟩ with u | v
  · have eq := u 0 vx
    change 0 = k+1 at eq
    omega
  · exact v a va rfl

theorem counterexample : ¬ satisfies sequence formula := by
  intro h
  obtain ⟨V,hv,vx,_,connected⟩ := (spec sequence).mp h 0 _ sequence.total trivial
  exact split V hv vx connected
#print axioms binding
#print axioms finite
#print axioms counterexample
end MDA.LocalConnection
