import Reindex
import Transfer
import Projection
import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Derived0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.closed (.cl (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (closed (cl A)))))" ∧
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
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.opened (.neg (.cl (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (open (neg (cl B))))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ (¬ (b0 z))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (¬ (b0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (¬ b0))) → (True ∧ b0) → (¬ (¬ b0)) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (b0 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (¬ b0))) → ((True ∧ b0) → b2) → ((¬ (¬ b0)) → b2) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (b0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.conj (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.sub (.cl (.meet (.cl (.var "A")) (.neg (.cl (.var "B"))))) (.interior (.join (.cl (.var "A")) (.neg (.cl (.var "B"))))))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (and (disj (cl A) B) (sub (cl (meet (cl A) (neg (cl B)))) (int (join (cl A) (neg (cl B))))))) (disj (cl A) (cl B)))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (¬ (b0 z))))))
  let b3 : X → Prop := I s (fun z => ((¬ (b1 z)) ∨ (¬ (¬ (b0 z)))))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (¬ (b0 z))))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → ((¬ b2) → b3) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ (¬ b0))))) → (b3 → ((¬ b1) ∨ (¬ (¬ b0)))) → (True ∧ b2) → (¬ v0) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (¬ (b0 z)))))) x) (iSub s (fun z => ((¬ (b1 z)) ∨ (¬ (¬ (b0 z))))) x) hx
  have lemma2 : ∀ x, (True ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => ((¬ (b1 z)) ∨ (¬ (¬ (b0 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → ((¬ b2) → b3) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ (¬ b0))))) → (b3 → ((¬ b1) ∨ (¬ (¬ b0)))) → (True ∧ b3) → (¬ v1) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (¬ (b0 z)))))) x) (iSub s (fun z => ((¬ (b1 z)) ∨ (¬ (¬ (b0 z))))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → ((¬ b2) → b3) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ (¬ b0))))) → (b3 → ((¬ b1) ∨ (¬ (¬ b0)))) → ((True ∧ b2) → b1) → ((True ∧ b3) → b0) → (¬ ((¬ b1) ∧ (¬ b0))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (¬ (b0 z)))))) x) (iSub s (fun z => ((¬ (b1 z)) ∨ (¬ (¬ (b0 z))))) x) (lemma0 x) (lemma2 x)
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.closed (.var "A"))) (.atom (.opened (.var "B")))) (.atom (.disj (.meet (.var "A") (.var "B")) (.cl (.neg (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (all B S (imp (and (closed A) (open B)) (disj (meet A B) (cl (neg (join A B)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z)))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (¬ ((v0 z) ∨ (v1 z))))) (s.inter _ _ s.total (interior s (fun z => (v1 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → b0) → (v1 → b1) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (¬ (v0 ∨ v1)))) → (True ∧ b1) → (¬ (¬ (v0 ∨ v1))) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z))))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → b0) → (v1 → b1) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (¬ (v0 ∨ v1)))) → ((True ∧ b1) → b2) → (¬ ((v0 ∧ v1) ∧ (¬ b2))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z))))) x) (lemma0 x)
#print axioms result3
end Case3
namespace Case4
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.closed (.var "A"))) (.atom (.opened (.var "B")))) (.atom (.disj (.cl (.meet (.var "A") (.var "B"))) (.neg (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result4 : conclusion.text = "(all A S (all B S (imp (and (closed A) (open B)) (disj (cl (meet A B)) (neg (join A B))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∧ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → b0) → (v1 → b1) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ v1))) → (True ∧ b0) → (¬ (v0 ∧ v1)) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → b0) → (v1 → b1) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ v1))) → ((True ∧ b0) → b2) → (¬ ((¬ b2) ∧ (¬ (v0 ∨ v1)))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (lemma0 x)
#print axioms result4
end Case4
namespace Case5
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.closed (.var "A"))) (.conj (.atom (.opened (.var "B"))) (.atom (.disj (.cl (.meet (.var "A") (.var "B"))) (.cl (.neg (.join (.var "A") (.var "B")))))))) (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result5 : conclusion.text = "(all A S (all B S (imp (and (closed A) (and (open B) (disj (cl (meet A B)) (cl (neg (join A B)))))) (sub (cl (meet A B)) (int (join A B))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  let b3 : X → Prop := I s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z)))))
  let b4 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  have lemma1 : ∀ x, (True ∧ (b3 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => ((v0 z) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v0) → b0) → (v1 → b1) → (¬ ((¬ b2) ∧ (¬ b3))) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ (¬ (v0 ∨ v1)))) → (b4 → (v0 ∨ v1)) → (True ∧ b3) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b4 : b4 <;> simp_all <;> by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z))))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v0) → b0) → (v1 → b1) → (¬ ((¬ b2) ∧ (¬ b3))) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ (¬ (v0 ∨ v1)))) → (b4 → (v0 ∨ v1)) → ((True ∧ b3) → b4) → ((¬ b2) → b4) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b4 : b4 <;> simp_all <;> by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z))))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (lemma1 x)
#print axioms result5
end Case5
end Derived0
namespace Case0
def conclusion : Formula := (.iff (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.closed (.var "A"))) (.atom (.opened (.var "B")))) (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.var "A") (.var "B")))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 4200000 in
theorem result0 : conclusion.text = "(iff (all A S (all B S (imp (and (closed A) (open B)) (sub (cl (meet A B)) (int (join A B)))))) (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))))" ∧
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
  have aux2 := (Derived0.Case2.result2.2.2 s).2
  unfold Derived0.Case2.conclusion at aux2
  have aux3 := (Derived0.Case3.result3.2.2 s).2
  unfold Derived0.Case3.conclusion at aux3
  have aux4 := (Derived0.Case4.result4.2.2 s).2
  unfold Derived0.Case4.conclusion at aux4
  have aux5 := (Derived0.Case5.result5.2.2 s).2
  unfold Derived0.Case5.conclusion at aux5
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 aux2 aux3 aux4 aux5 ⊢
  constructor
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (K s v)) (fun v w : X → Prop => (fun z => ¬ (K s w) z)) h ?_
    intro v w inst ht
    exact aux2 v trivial w trivial ⟨ht.1, ht.2, (inst ⟨(aux0 v trivial w trivial ht), (aux1 v trivial w trivial ht)⟩)⟩
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (fun z => v z ∧ w z)) (fun v w : X → Prop => (fun z => ¬ (fun z => v z ∨ w z) z)) h ?_
    intro v w inst ht
    exact aux5 v trivial w trivial ⟨ht.1, ht.2, (inst ⟨(aux3 v trivial w trivial ht), (aux4 v trivial w trivial ht)⟩)⟩
#print axioms result0
end Case0
namespace Derived1
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.closed (.cl (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (closed (cl A)))))" ∧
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
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.conj (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.sub (.cl (.meet (.cl (.var "A")) (.interior (.neg (.var "B"))))) (.meet (.cl (.var "A")) (.interior (.join (.neg (.var "B")) (.cl (.var "A"))))))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (and (disj (cl A) B) (sub (cl (meet (cl A) (int (neg B)))) (meet (cl A) (int (join (neg B) (cl A))))))) (disj (cl A) (cl B)))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ ((¬ (b1 z)) ∧ (b0 z))))
  let b3 : X → Prop := I s (fun z => ((¬ (v1 z)) ∨ (¬ (b1 z))))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((¬ (b1 z)) ∧ (b0 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → ((¬ b2) → ((¬ b1) ∧ b3)) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ b0))) → (b3 → ((¬ v1) ∨ (¬ b1))) → (True ∧ b2) → (¬ v0) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (b0 z)))) x) (iSub s (fun z => ((¬ (v1 z)) ∨ (¬ (b1 z)))) x) hx
  have lemma2 : ∀ x, (True ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => ((¬ (v1 z)) ∨ (¬ (b1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → ((¬ b2) → ((¬ b1) ∧ b3)) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ b0))) → (b3 → ((¬ v1) ∨ (¬ b1))) → (True ∧ b3) → (¬ v1) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (b0 z)))) x) (iSub s (fun z => ((¬ (v1 z)) ∨ (¬ (b1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → ((¬ b2) → ((¬ b1) ∧ b3)) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ b0))) → (b3 → ((¬ v1) ∨ (¬ b1))) → ((True ∧ b2) → b1) → ((True ∧ b3) → b0) → (¬ ((¬ b1) ∧ (¬ b0))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (b0 z)))) x) (iSub s (fun z => ((¬ (v1 z)) ∨ (¬ (b1 z)))) x) (lemma0 x) (lemma2 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.closed (.var "A"))) (.atom (.disj (.meet (.var "A") (.interior (.var "B"))) (.cl (.neg (.join (.var "B") (.var "A")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B S (imp (closed A) (disj (meet A (int B)) (cl (neg (join B A)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ (¬ ((v1 z) ∨ (v0 z)))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (¬ ((v1 z) ∨ (v0 z))))) (s.inter _ _ s.total (interior s (fun z => (v1 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → b0) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (¬ (v1 ∨ v0)))) → (True ∧ b1) → (¬ (¬ (v1 ∨ v0))) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (¬ ((v1 z) ∨ (v0 z))))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → b0) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (¬ (v1 ∨ v0)))) → ((True ∧ b1) → b2) → (¬ ((v0 ∧ b1) ∧ (¬ b2))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (¬ ((v1 z) ∨ (v0 z))))) x) (lemma0 x)
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.closed (.var "A"))) (.atom (.disj (.cl (.meet (.var "A") (.interior (.var "B")))) (.neg (.join (.var "B") (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (all B S (imp (closed A) (disj (cl (meet A (int B))) (neg (join B A))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (b1 z))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∧ (b1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → b0) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ b1))) → (True ∧ b0) → (¬ (v0 ∧ b1)) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → b0) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ b1))) → ((True ∧ b0) → b2) → (¬ ((¬ b2) ∧ (¬ (v1 ∨ v0)))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b1 z)))) x) (lemma0 x)
#print axioms result3
end Case3
namespace Case4
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.closed (.var "A"))) (.atom (.disj (.cl (.meet (.var "A") (.interior (.var "B")))) (.cl (.neg (.join (.var "B") (.var "A"))))))) (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result4 : conclusion.text = "(all A S (all B S (imp (and (closed A) (disj (cl (meet A (int B))) (cl (neg (join B A))))) (sub (cl (meet A (int B))) (meet A (int (join B A)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (b1 z))))
  let b3 : X → Prop := I s (fun z => (¬ (¬ ((v1 z) ∨ (v0 z)))))
  let b4 : X → Prop := I s (fun z => ((v1 z) ∨ (v0 z)))
  have lemma1 : ∀ x, (True ∧ (b3 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => ((v1 z) ∨ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ ((v1 z) ∨ (v0 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v0) → b0) → (¬ ((¬ b2) ∧ (¬ b3))) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ b1))) → (b3 → (¬ (¬ (v1 ∨ v0)))) → (b4 → (v1 ∨ v0)) → (True ∧ b3) → (v1 ∨ v0) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b4 : b4 <;> simp_all <;> by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b1 z)))) x) (iSub s (fun z => (¬ (¬ ((v1 z) ∨ (v0 z))))) x) (iSub s (fun z => ((v1 z) ∨ (v0 z))) x) hx
  have lemma4 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∧ (b1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v0) → b0) → (¬ ((¬ b2) ∧ (¬ b3))) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ b1))) → (b3 → (¬ (¬ (v1 ∨ v0)))) → (b4 → (v1 ∨ v0)) → (True ∧ b0) → (¬ (v0 ∧ b1)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b4 : b4 <;> simp_all <;> by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b1 z)))) x) (iSub s (fun z => (¬ (¬ ((v1 z) ∨ (v0 z))))) x) (iSub s (fun z => ((v1 z) ∨ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v0) → b0) → (¬ ((¬ b2) ∧ (¬ b3))) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ b1))) → (b3 → (¬ (¬ (v1 ∨ v0)))) → (b4 → (v1 ∨ v0)) → ((True ∧ b3) → b4) → ((True ∧ b0) → b2) → ((¬ b2) → (v0 ∧ b4)) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b4 : b4 <;> simp_all <;> by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b1 z)))) x) (iSub s (fun z => (¬ (¬ ((v1 z) ∨ (v0 z))))) x) (iSub s (fun z => ((v1 z) ∨ (v0 z))) x) (lemma1 x) (lemma4 x)
#print axioms result4
end Case4
end Derived1
namespace Case1
def conclusion : Formula := (.iff (.univ "A" .S (.univ "B" .S (.imp (.atom (.closed (.var "A"))) (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A"))))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 4200000 in
theorem result1 : conclusion.text = "(iff (all A S (all B S (imp (closed A) (sub (cl (meet A (int B))) (meet A (int (join B A))))))) (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))))" ∧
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
  have aux3 := (Derived1.Case3.result3.2.2 s).2
  unfold Derived1.Case3.conclusion at aux3
  have aux4 := (Derived1.Case4.result4.2.2 s).2
  unfold Derived1.Case4.conclusion at aux4
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 aux2 aux3 aux4 ⊢
  constructor
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (K s v)) (fun v w : X → Prop => (fun z => ¬ w z)) h ?_
    intro v w inst ht
    exact aux1 v trivial w trivial ⟨ht.1, ht.2, (inst (aux0 v trivial w trivial ht))⟩
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (fun z => v z ∧ (I s w) z)) (fun v w : X → Prop => (fun z => ¬ (fun z => w z ∨ v z) z)) h ?_
    intro v w inst ht
    exact aux4 v trivial w trivial ⟨ht, (inst ⟨(aux2 v trivial w trivial ht), (aux3 v trivial w trivial ht)⟩)⟩
#print axioms result1
end Case1
namespace Derived2
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.opened (.neg (.cl (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (open (neg (cl A))))))" ∧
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
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.closed (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (closed (cl B)))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ (¬ (b0 z))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (¬ (b0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (¬ b0))) → (True ∧ b0) → (¬ (¬ b0)) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (b0 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (¬ b0))) → ((True ∧ b0) → b2) → ((¬ (¬ b0)) → b2) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (b0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.conj (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.sub (.cl (.meet (.neg (.cl (.var "A"))) (.cl (.var "B")))) (.interior (.join (.neg (.cl (.var "A"))) (.cl (.var "B")))))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (and (disj (cl A) B) (sub (cl (meet (neg (cl A)) (cl B))) (int (join (neg (cl A)) (cl B)))))) (disj (cl A) (cl B)))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ ((¬ (¬ (b1 z))) ∧ (¬ (b0 z)))))
  let b3 : X → Prop := I s (fun z => ((¬ (¬ (b1 z))) ∨ (¬ (b0 z))))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((¬ (¬ (b1 z))) ∧ (¬ (b0 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → ((¬ b2) → b3) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ (¬ b1)) ∧ (¬ b0)))) → (b3 → ((¬ (¬ b1)) ∨ (¬ b0))) → (True ∧ b2) → (¬ v1) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (¬ (b1 z))) ∧ (¬ (b0 z))))) x) (iSub s (fun z => ((¬ (¬ (b1 z))) ∨ (¬ (b0 z)))) x) hx
  have lemma2 : ∀ x, (True ∧ (b3 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => ((¬ (¬ (b1 z))) ∨ (¬ (b0 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → ((¬ b2) → b3) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ (¬ b1)) ∧ (¬ b0)))) → (b3 → ((¬ (¬ b1)) ∨ (¬ b0))) → (True ∧ b3) → (¬ v0) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (¬ (b1 z))) ∧ (¬ (b0 z))))) x) (iSub s (fun z => ((¬ (¬ (b1 z))) ∨ (¬ (b0 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → ((¬ b2) → b3) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ (¬ b1)) ∧ (¬ b0)))) → (b3 → ((¬ (¬ b1)) ∨ (¬ b0))) → ((True ∧ b2) → b0) → ((True ∧ b3) → b1) → (¬ ((¬ b1) ∧ (¬ b0))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (¬ (b1 z))) ∧ (¬ (b0 z))))) x) (iSub s (fun z => ((¬ (¬ (b1 z))) ∨ (¬ (b0 z)))) x) (lemma0 x) (lemma2 x)
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.opened (.var "A"))) (.atom (.closed (.var "B")))) (.atom (.disj (.meet (.var "A") (.var "B")) (.cl (.neg (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (all B S (imp (and (open A) (closed B)) (disj (meet A B) (cl (neg (join A B)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b2 : X → Prop := I s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z)))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (¬ ((v0 z) ∨ (v1 z))))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → ((¬ v1) → b1) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (¬ (v0 ∨ v1)))) → (True ∧ b0) → (¬ (¬ (v0 ∨ v1))) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z))))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → ((¬ v1) → b1) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (¬ (v0 ∨ v1)))) → ((True ∧ b0) → b2) → (¬ ((v0 ∧ v1) ∧ (¬ b2))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z))))) x) (lemma0 x)
#print axioms result3
end Case3
namespace Case4
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.opened (.var "A"))) (.atom (.closed (.var "B")))) (.atom (.disj (.cl (.meet (.var "A") (.var "B"))) (.neg (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result4 : conclusion.text = "(all A S (all B S (imp (and (open A) (closed B)) (disj (cl (meet A B)) (neg (join A B))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ ((v0 z) ∧ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → ((¬ v1) → b1) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (v0 ∧ v1))) → (True ∧ b1) → (¬ (v0 ∧ v1)) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → ((¬ v1) → b1) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (v0 ∧ v1))) → ((True ∧ b1) → b2) → (¬ ((¬ b2) ∧ (¬ (v0 ∨ v1)))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (lemma0 x)
#print axioms result4
end Case4
namespace Case5
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.opened (.var "A"))) (.conj (.atom (.closed (.var "B"))) (.atom (.disj (.cl (.meet (.var "A") (.var "B"))) (.cl (.neg (.join (.var "A") (.var "B")))))))) (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result5 : conclusion.text = "(all A S (all B S (imp (and (open A) (and (closed B) (disj (cl (meet A B)) (cl (neg (join A B)))))) (sub (cl (meet A B)) (int (join A B))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  let b3 : X → Prop := I s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z)))))
  let b4 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  have lemma1 : ∀ x, (True ∧ (b3 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => ((v0 z) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → b0) → ((¬ v1) → b1) → (¬ ((¬ b2) ∧ (¬ b3))) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ (¬ (v0 ∨ v1)))) → (b4 → (v0 ∨ v1)) → (True ∧ b3) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b4 : b4 <;> simp_all <;> by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z))))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → b0) → ((¬ v1) → b1) → (¬ ((¬ b2) ∧ (¬ b3))) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ (¬ (v0 ∨ v1)))) → (b4 → (v0 ∨ v1)) → ((True ∧ b3) → b4) → ((¬ b2) → b4) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b4 : b4 <;> simp_all <;> by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (v1 z))))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (lemma1 x)
#print axioms result5
end Case5
end Derived2
namespace Case2
def conclusion : Formula := (.iff (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.opened (.var "A"))) (.atom (.closed (.var "B")))) (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.var "A") (.var "B")))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 4200000 in
theorem result2 : conclusion.text = "(iff (all A S (all B S (imp (and (open A) (closed B)) (sub (cl (meet A B)) (int (join A B)))))) (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))))" ∧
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
  have aux3 := (Derived2.Case3.result3.2.2 s).2
  unfold Derived2.Case3.conclusion at aux3
  have aux4 := (Derived2.Case4.result4.2.2 s).2
  unfold Derived2.Case4.conclusion at aux4
  have aux5 := (Derived2.Case5.result5.2.2 s).2
  unfold Derived2.Case5.conclusion at aux5
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 aux2 aux3 aux4 aux5 ⊢
  constructor
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (fun z => ¬ (K s v) z)) (fun v w : X → Prop => (K s w)) h ?_
    intro v w inst ht
    exact aux2 v trivial w trivial ⟨ht.1, ht.2, (inst ⟨(aux0 v trivial w trivial ht), (aux1 v trivial w trivial ht)⟩)⟩
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (fun z => v z ∧ w z)) (fun v w : X → Prop => (fun z => ¬ (fun z => v z ∨ w z) z)) h ?_
    intro v w inst ht
    exact aux5 v trivial w trivial ⟨ht.1, ht.2, (inst ⟨(aux3 v trivial w trivial ht), (aux4 v trivial w trivial ht)⟩)⟩
#print axioms result2
end Case2
namespace Derived3
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.opened (.neg (.cl (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (open (neg (cl A))))))" ∧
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
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.conj (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.sub (.join (.neg (.cl (.var "A"))) (.cl (.meet (.var "B") (.neg (.cl (.var "A")))))) (.interior (.join (.neg (.cl (.var "A"))) (.cl (.var "B")))))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (and (disj A (cl B)) (and (disj (cl A) B) (sub (join (neg (cl A)) (cl (meet B (neg (cl A))))) (int (join (neg (cl A)) (cl B)))))) (disj (cl A) (cl B)))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ ((v1 z) ∧ (¬ (¬ (b1 z))))))
  let b3 : X → Prop := I s (fun z => ((¬ (¬ (b1 z))) ∨ (¬ (b0 z))))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v1 z) ∧ (¬ (¬ (b1 z))))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (((¬ (¬ b1)) ∨ (¬ b2)) → b3) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (v1 ∧ (¬ (¬ b1))))) → (b3 → ((¬ (¬ b1)) ∨ (¬ b0))) → (True ∧ b2) → (¬ v1) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((v1 z) ∧ (¬ (¬ (b1 z)))))) x) (iSub s (fun z => ((¬ (¬ (b1 z))) ∨ (¬ (b0 z)))) x) hx
  have lemma1 : ∀ x, (True ∧ (b3 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => ((¬ (¬ (b1 z))) ∨ (¬ (b0 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (((¬ (¬ b1)) ∨ (¬ b2)) → b3) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (v1 ∧ (¬ (¬ b1))))) → (b3 → ((¬ (¬ b1)) ∨ (¬ b0))) → (True ∧ b3) → (¬ v0) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((v1 z) ∧ (¬ (¬ (b1 z)))))) x) (iSub s (fun z => ((¬ (¬ (b1 z))) ∨ (¬ (b0 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (¬ (v0 ∧ (¬ b0))) → (¬ ((¬ b1) ∧ v1)) → (((¬ (¬ b1)) ∨ (¬ b2)) → b3) → (b0 → (¬ v1)) → (b1 → (¬ v0)) → (b2 → (¬ (v1 ∧ (¬ (¬ b1))))) → (b3 → ((¬ (¬ b1)) ∨ (¬ b0))) → ((True ∧ b2) → b0) → ((True ∧ b3) → b1) → (¬ ((¬ b1) ∧ (¬ b0))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2.1 x) (h0.2.2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((v1 z) ∧ (¬ (¬ (b1 z)))))) x) (iSub s (fun z => ((¬ (¬ (b1 z))) ∨ (¬ (b0 z)))) x) (lemma0 x) (lemma1 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.opened (.var "A"))) (.atom (.disj (.meet (.var "B") (.var "A")) (.cl (.neg (.join (.var "A") (.cl (.var "B"))))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B S (imp (open A) (disj (meet B A) (cl (neg (join A (cl B))))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b2 : X → Prop := I s (fun z => (¬ (¬ ((v0 z) ∨ (¬ (b1 z))))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (¬ ((v0 z) ∨ (¬ (b1 z)))))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (¬ (v0 ∨ (¬ b1))))) → (True ∧ b0) → (¬ (¬ (v0 ∨ (¬ b1)))) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (¬ (b1 z)))))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (¬ (v0 ∨ (¬ b1))))) → ((True ∧ b0) → b2) → (¬ ((v1 ∧ v0) ∧ (¬ b2))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (¬ (b1 z)))))) x) (lemma0 x)
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.opened (.var "A"))) (.atom (.disj (.cl (.meet (.var "B") (.var "A"))) (.neg (.join (.var "A") (.cl (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (all B S (imp (open A) (disj (cl (meet B A)) (neg (join A (cl B)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ ((v1 z) ∧ (v0 z))))
  let b2 : X → Prop := I s (fun z => (¬ (v1 z)))
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ ((v1 z) ∧ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → (b0 → v0) → (b1 → (¬ (v1 ∧ v0))) → (b2 → (¬ v1)) → (True ∧ b2) → (¬ (v1 ∧ v0)) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → (b0 → v0) → (b1 → (¬ (v1 ∧ v0))) → (b2 → (¬ v1)) → ((True ∧ b2) → b1) → (¬ ((¬ b1) ∧ (¬ (v0 ∨ (¬ b2))))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (v1 z))) x) (lemma1 x)
#print axioms result3
end Case3
namespace Case4
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.opened (.var "A"))) (.atom (.disj (.cl (.meet (.var "B") (.var "A"))) (.cl (.neg (.join (.var "A") (.cl (.var "B")))))))) (.atom (.sub (.join (.var "A") (.cl (.meet (.var "B") (.var "A")))) (.interior (.join (.var "A") (.cl (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result4 : conclusion.text = "(all A S (all B S (imp (and (open A) (disj (cl (meet B A)) (cl (neg (join A (cl B)))))) (sub (join A (cl (meet B A))) (int (join A (cl B)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ ((v1 z) ∧ (v0 z))))
  let b2 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (¬ ((v0 z) ∨ (¬ (b2 z))))))
  let b4 : X → Prop := I s (fun z => ((v0 z) ∨ (¬ (b2 z))))
  have lemma1 : ∀ x, (True ∧ (b0 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (¬ ((v0 z) ∨ (¬ (b2 z)))))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → b0) → (¬ ((¬ b1) ∧ (¬ b3))) → (b0 → v0) → (b1 → (¬ (v1 ∧ v0))) → (b2 → (¬ v1)) → (b3 → (¬ (¬ (v0 ∨ (¬ b2))))) → (b4 → (v0 ∨ (¬ b2))) → (True ∧ b0) → (¬ (¬ (v0 ∨ (¬ b2)))) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b4 : b4 <;> simp_all <;> by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (¬ (b2 z)))))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b2 z)))) x) hx
  have lemma2 : ∀ x, (True ∧ (b3 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => ((v0 z) ∨ (¬ (b2 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ ((v0 z) ∨ (¬ (b2 z))))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → b0) → (¬ ((¬ b1) ∧ (¬ b3))) → (b0 → v0) → (b1 → (¬ (v1 ∧ v0))) → (b2 → (¬ v1)) → (b3 → (¬ (¬ (v0 ∨ (¬ b2))))) → (b4 → (v0 ∨ (¬ b2))) → (True ∧ b3) → (v0 ∨ (¬ b2)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b4 : b4 <;> simp_all <;> by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (¬ (b2 z)))))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b2 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → b0) → (¬ ((¬ b1) ∧ (¬ b3))) → (b0 → v0) → (b1 → (¬ (v1 ∧ v0))) → (b2 → (¬ v1)) → (b3 → (¬ (¬ (v0 ∨ (¬ b2))))) → (b4 → (v0 ∨ (¬ b2))) → ((True ∧ b0) → b3) → ((True ∧ b3) → b4) → ((v0 ∨ (¬ b1)) → b4) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases split_b4 : b4 <;> simp_all <;> by_cases split_b3 : b3 <;> simp_all <;> by_cases split_b2 : b2 <;> simp_all <;> by_cases split_b1 : b1 <;> simp_all <;> by_cases split_b0 : b0 <;> simp_all <;> by_cases split_v1 : v1 <;> simp_all <;> by_cases split_v0 : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (¬ ((v0 z) ∨ (¬ (b2 z)))))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b2 z)))) x) (lemma1 x) (lemma2 x)
#print axioms result4
end Case4
end Derived3
namespace Case3
def conclusion : Formula := (.iff (.univ "A" .S (.univ "B" .S (.imp (.atom (.opened (.var "A"))) (.atom (.sub (.join (.var "A") (.cl (.meet (.var "B") (.var "A")))) (.interior (.join (.var "A") (.cl (.var "B"))))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 4200000 in
theorem result3 : conclusion.text = "(iff (all A S (all B S (imp (open A) (sub (join A (cl (meet B A))) (int (join A (cl B))))))) (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))))" ∧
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
  have aux3 := (Derived3.Case3.result3.2.2 s).2
  unfold Derived3.Case3.conclusion at aux3
  have aux4 := (Derived3.Case4.result4.2.2 s).2
  unfold Derived3.Case4.conclusion at aux4
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 aux2 aux3 aux4 ⊢
  constructor
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (fun z => ¬ (K s v) z)) (fun v w : X → Prop => w) h ?_
    intro v w inst ht
    exact aux1 v trivial w trivial ⟨ht.1, ht.2, (inst (aux0 v trivial w trivial ht))⟩
  · intro h
    refine MDA.Reindex.pair (fun v w : X → Prop => (fun z => w z ∧ v z)) (fun v w : X → Prop => (fun z => ¬ (fun z => v z ∨ (K s w) z) z)) h ?_
    intro v w inst ht
    exact aux4 v trivial w trivial ⟨ht, (inst ⟨(aux2 v trivial w trivial ht), (aux3 v trivial w trivial ht)⟩)⟩
#print axioms result3
end Case3
