import Reindex
import Transfer
import Projection
import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Derived0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.var "B"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) B))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (v1 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (b0 → v0) → (b1 → v1) → (b2 → (¬ v0)) → (True ∧ b1) → (¬ v0) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (b0 → v0) → (b1 → v1) → (b2 → (¬ v0)) → ((True ∧ b1) → b2) → (¬ ((¬ b2) ∧ v1)) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.conj (.atom (.opened (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (and (disj A B) (and (open A) (and (open B) (disj (cl A) (cl B))))) (disj (cl A) (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (v1 z)))
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (¬ ((¬ b2) ∧ (¬ b3))) → (b0 → v0) → (b1 → v1) → (b2 → (¬ v0)) → (b3 → (¬ v1)) → (¬ ((¬ b2) ∧ (¬ b3))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2.1 x) (h0.2.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (v1 z))) x)
#print axioms result1
end Case1
end Derived0
namespace Case0
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 4200000 in
theorem result0 : conclusion.text = "(imp (all A S (all B S (imp (disj (cl A) B) (disj (cl A) (cl B))))) (all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have aux0 := (Derived0.Case0.result0.2.2 s).2
  unfold Derived0.Case0.conclusion at aux0
  have aux1 := (Derived0.Case1.result1.2.2 s).2
  unfold Derived0.Case1.conclusion at aux1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 ⊢
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => v) (fun v w : X → Prop => w) h ?_
    intro v w inst ht
    exact aux1 v trivial w trivial ⟨ht.1, ht.2.1, ht.2.2, (inst (aux0 v trivial w trivial ht))⟩
#print axioms result0
end Case0
namespace Derived1
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.var "A") (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj A (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (b0 → v0) → (b1 → v1) → (b2 → (¬ v1)) → (True ∧ b0) → (¬ v1) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (b0 → v0) → (b1 → v1) → (b2 → (¬ v1)) → ((True ∧ b0) → b2) → (¬ (v0 ∧ (¬ b2))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.var "B"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) B))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (v1 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (b0 → v0) → (b1 → v1) → (b2 → (¬ v0)) → (True ∧ b1) → (¬ v0) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (b0 → v0) → (b1 → v1) → (b2 → (¬ v0)) → ((True ∧ b1) → b2) → (¬ ((¬ b2) ∧ v1)) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.conj (.atom (.opened (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B S (imp (and (disj A B) (and (open A) (and (open B) (disj (cl A) (cl B))))) (disj (cl A) (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (v1 z)))
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (¬ ((¬ b2) ∧ (¬ b3))) → (b0 → v0) → (b1 → v1) → (b2 → (¬ v0)) → (b3 → (¬ v1)) → (¬ ((¬ b2) ∧ (¬ b3))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2.1 x) (h0.2.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (v1 z))) x)
#print axioms result2
end Case2
end Derived1
namespace Case1
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 4200000 in
theorem result1 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))) (all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have aux0 := (Derived1.Case0.result0.2.2 s).2
  unfold Derived1.Case0.conclusion at aux0
  have aux1 := (Derived1.Case1.result1.2.2 s).2
  unfold Derived1.Case1.conclusion at aux1
  have aux2 := (Derived1.Case2.result2.2.2 s).2
  unfold Derived1.Case2.conclusion at aux2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 aux2 ⊢
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => v) (fun v w : X → Prop => w) h ?_
    intro v w inst ht
    exact aux2 v trivial w trivial ⟨ht.1, ht.2.1, ht.2.2, (inst ⟨(aux0 v trivial w trivial ht), (aux1 v trivial w trivial ht)⟩)⟩
#print axioms result1
end Case1
namespace Derived2
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.neg (.cl (.var "B"))) (.var "B"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (disj A (cl B)) (disj (neg (cl B)) B))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  intro x
  have step : ∀ (v0 v1 b0 : Prop), (¬ (v0 ∧ (¬ b0))) → (b0 → (¬ v1)) → (¬ ((¬ (¬ b0)) ∧ v1)) := by
    intro v0 v1 b0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (h0 x) (iSub s (fun z => (¬ (v1 z))) x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.opened (.neg (.cl (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (disj A (cl B)) (open (neg (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => (¬ (¬ (b0 z))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (¬ (b0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (¬ (v0 ∧ (¬ b0))) → (b0 → (¬ v1)) → (b1 → (¬ (¬ b0))) → (True ∧ b0) → (¬ (¬ b0)) := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ (b0 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (¬ (v0 ∧ (¬ b0))) → (b0 → (¬ v1)) → (b1 → (¬ (¬ b0))) → ((True ∧ b0) → b1) → ((¬ (¬ b0)) → b1) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ (b0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.neg (.cl (.var "B")))) (.cl (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl (neg (cl B))) (cl B))) (disj (cl A) (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => (¬ (¬ (¬ (b0 z)))))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (¬ (b0 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ (¬ b0))) → (b0 → (¬ v1)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ v0)) → (True ∧ b1) → (¬ v0) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ (¬ b0))) → (b0 → (¬ v1)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ v0)) → ((True ∧ b1) → b2) → (¬ ((¬ b2) ∧ (¬ b0))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) (lemma0 x)
#print axioms result2
end Case2
end Derived2
namespace Case2
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.atom (.opened (.var "A")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 4200000 in
theorem result2 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A B) (open A)) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj A (cl B)) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have aux0 := (Derived2.Case0.result0.2.2 s).2
  unfold Derived2.Case0.conclusion at aux0
  have aux1 := (Derived2.Case1.result1.2.2 s).2
  unfold Derived2.Case1.conclusion at aux1
  have aux2 := (Derived2.Case2.result2.2.2 s).2
  unfold Derived2.Case2.conclusion at aux2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 aux2 ⊢
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (fun z => ¬ (K s w) z)) (fun v w : X → Prop => w) h ?_
    intro v w inst ht
    exact aux2 v trivial w trivial ⟨ht, (inst ⟨(aux0 v trivial w trivial ht), (aux1 v trivial w trivial ht)⟩)⟩
#print axioms result2
end Case2
namespace Derived3
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.neg (.cl (.var "A"))) (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (disj (cl A) B) (disj (neg (cl A)) A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v0 z)))
  intro x
  have step : ∀ (v0 v1 b0 : Prop), (¬ ((¬ b0) ∧ v1)) → (b0 → (¬ v0)) → (¬ ((¬ (¬ b0)) ∧ v0)) := by
    intro v0 v1 b0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.opened (.neg (.cl (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (disj (cl A) B) (open (neg (cl A))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b1 : X → Prop := I s (fun z => (¬ (¬ (b0 z))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (¬ (b0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (¬ ((¬ b0) ∧ v1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ b0))) → (True ∧ b0) → (¬ (¬ b0)) := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (b0 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (¬ ((¬ b0) ∧ v1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ b0))) → ((True ∧ b0) → b1) → ((¬ (¬ b0)) → b1) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (b0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.cl (.neg (.cl (.var "A")))) (.cl (.var "A"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B S (imp (and (disj (cl A) B) (disj (cl (neg (cl A))) (cl A))) (disj (cl A) (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b1 : X → Prop := I s (fun z => (¬ (¬ (¬ (b0 z)))))
  let b2 : X → Prop := I s (fun z => (¬ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (¬ (b0 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ ((¬ b0) ∧ v1)) → (¬ ((¬ b1) ∧ (¬ b0))) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ v1)) → (True ∧ b1) → (¬ v1) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ ((¬ b0) ∧ v1)) → (¬ ((¬ b1) ∧ (¬ b0))) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ v1)) → ((True ∧ b1) → b2) → (¬ ((¬ b0) ∧ (¬ b2))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (v1 z))) x) (lemma0 x)
#print axioms result2
end Case2
end Derived3
namespace Case3
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.atom (.opened (.var "A")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 4200000 in
theorem result3 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A B) (open A)) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj (cl A) B) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have aux0 := (Derived3.Case0.result0.2.2 s).2
  unfold Derived3.Case0.conclusion at aux0
  have aux1 := (Derived3.Case1.result1.2.2 s).2
  unfold Derived3.Case1.conclusion at aux1
  have aux2 := (Derived3.Case2.result2.2.2 s).2
  unfold Derived3.Case2.conclusion at aux2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 aux2 ⊢
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (fun z => ¬ (K s v) z)) (fun v w : X → Prop => v) h ?_
    intro v w inst ht
    exact aux2 v trivial w trivial ⟨ht, (inst ⟨(aux0 v trivial w trivial ht), (aux1 v trivial w trivial ht)⟩)⟩
#print axioms result3
end Case3
namespace Derived4
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.neg (.cl (.var "A"))) (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (neg (cl A)) A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (¬ ((¬ (¬ b1)) ∧ v0)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.opened (.neg (.cl (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (open (neg (cl A))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (¬ (b1 z))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (¬ (b1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (¬ b1))) → (True ∧ b1) → (¬ (¬ b1)) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (b1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (¬ b1))) → ((True ∧ b1) → b2) → ((¬ (¬ b1)) → b2) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (b1 z)))) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.conj (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.cl (.neg (.cl (.var "A")))) (.cl (.var "A")))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (and (disj (cl A) B) (disj (cl (neg (cl A))) (cl A)))) (disj (cl A) (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (¬ (¬ (b1 z)))))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (¬ (b1 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (¬ ((¬ b2) ∧ (¬ b1))) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (¬ (¬ b1)))) → (True ∧ b2) → (¬ v1) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b1 z))))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (¬ ((¬ b2) ∧ (¬ b1))) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (¬ (¬ b1)))) → ((True ∧ b2) → b0) → (¬ ((¬ b1) ∧ (¬ b0))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b1 z))))) x) (lemma0 x)
#print axioms result2
end Case2
end Derived4
namespace Case4
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.atom (.opened (.var "A")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 4200000 in
theorem result4 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A B) (open A)) (disj (cl A) (cl B))))) (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have aux0 := (Derived4.Case0.result0.2.2 s).2
  unfold Derived4.Case0.conclusion at aux0
  have aux1 := (Derived4.Case1.result1.2.2 s).2
  unfold Derived4.Case1.conclusion at aux1
  have aux2 := (Derived4.Case2.result2.2.2 s).2
  unfold Derived4.Case2.conclusion at aux2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 aux2 ⊢
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (fun z => ¬ (K s v) z)) (fun v w : X → Prop => v) h ?_
    intro v w inst ht
    exact aux2 v trivial w trivial ⟨ht.1, ht.2, (inst ⟨(aux0 v trivial w trivial ht), (aux1 v trivial w trivial ht)⟩)⟩
#print axioms result4
end Case4
namespace Derived5
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.var "A") (.var "B"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj A B))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (v1 z))
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (b0 → v0) → (b1 → v1) → (¬ (v0 ∧ v1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.opened (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (open A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (v1 z))
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (b0 → v0) → (b1 → v1) → (v0 → b0) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.conj (.atom (.opened (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B S (imp (and (disj A B) (and (open A) (and (open B) (disj (cl A) (cl B))))) (disj (cl A) (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (v1 z)))
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ v1)) → (v0 → b0) → (v1 → b1) → (¬ ((¬ b2) ∧ (¬ b3))) → (b0 → v0) → (b1 → v1) → (b2 → (¬ v0)) → (b3 → (¬ v1)) → (¬ ((¬ b2) ∧ (¬ b3))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2.1 x) (h0.2.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (v1 z))) x)
#print axioms result2
end Case2
end Derived5
namespace Case5
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.atom (.opened (.var "A")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 4200000 in
theorem result5 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A B) (open A)) (disj (cl A) (cl B))))) (all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have aux0 := (Derived5.Case0.result0.2.2 s).2
  unfold Derived5.Case0.conclusion at aux0
  have aux1 := (Derived5.Case1.result1.2.2 s).2
  unfold Derived5.Case1.conclusion at aux1
  have aux2 := (Derived5.Case2.result2.2.2 s).2
  unfold Derived5.Case2.conclusion at aux2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 aux2 ⊢
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => v) (fun v w : X → Prop => w) h ?_
    intro v w inst ht
    exact aux2 v trivial w trivial ⟨ht.1, ht.2.1, ht.2.2, (inst ⟨(aux0 v trivial w trivial ht), (aux1 v trivial w trivial ht)⟩)⟩
#print axioms result5
end Case5
