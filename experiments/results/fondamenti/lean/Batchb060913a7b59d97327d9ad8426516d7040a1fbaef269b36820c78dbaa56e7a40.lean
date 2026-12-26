import Reindex
import Transfer
import Projection
import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Derived0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .O (.imp (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A")))))) (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B O (imp (sub (cl (meet A (int B))) (meet A (int (join B A)))) (sub (cl (meet A B)) (int (join A B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v1 z))
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (b0 z))))
  let b2 : X → Prop := I s (fun z => ((v1 z) ∨ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  let b4 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ ((v0 z) ∧ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∧ (b0 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v1 → b0) → ((¬ b1) → (v0 ∧ b2)) → (b0 → v1) → (b1 → (¬ (v0 ∧ b0))) → (b2 → (v1 ∨ v0)) → (b3 → (¬ (v0 ∧ v1))) → (b4 → (v0 ∨ v1)) → (True ∧ b1) → (¬ (v0 ∧ v1)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) ((openTest s _).mp d1 x) (h0 x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b0 z)))) x) (iSub s (fun z => ((v1 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => ((v0 z) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => ((v1 z) ∨ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v1 → b0) → ((¬ b1) → (v0 ∧ b2)) → (b0 → v1) → (b1 → (¬ (v0 ∧ b0))) → (b2 → (v1 ∨ v0)) → (b3 → (¬ (v0 ∧ v1))) → (b4 → (v0 ∨ v1)) → (True ∧ b2) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) ((openTest s _).mp d1 x) (h0 x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b0 z)))) x) (iSub s (fun z => ((v1 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v1 → b0) → ((¬ b1) → (v0 ∧ b2)) → (b0 → v1) → (b1 → (¬ (v0 ∧ b0))) → (b2 → (v1 ∨ v0)) → (b3 → (¬ (v0 ∧ v1))) → (b4 → (v0 ∨ v1)) → ((True ∧ b1) → b3) → ((True ∧ b2) → b4) → ((¬ b3) → b4) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) ((openTest s _).mp d1 x) (h0 x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b0 z)))) x) (iSub s (fun z => ((v1 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (lemma0 x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.closed (.var "A"))) (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.interior (.join (.var "A") (.interior (.var "B"))))))) (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (and (closed A) (sub (cl (meet A (int B))) (int (join A (int B))))) (sub (cl (meet A (int B))) (meet A (int (join B A)))))))" ∧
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
  let b3 : X → Prop := I s (fun z => ((v0 z) ∨ (b1 z)))
  let b4 : X → Prop := I s (fun z => ((v1 z) ∨ (v0 z)))
  have lemma1 : ∀ x, (True ∧ (b3 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => ((v1 z) ∨ (v0 z))) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (b1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v0) → b0) → ((¬ b2) → b3) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ b1))) → (b3 → (v0 ∨ b1)) → (b4 → (v1 ∨ v0)) → (True ∧ b3) → (v1 ∨ v0) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b1 z)))) x) (iSub s (fun z => ((v0 z) ∨ (b1 z))) x) (iSub s (fun z => ((v1 z) ∨ (v0 z))) x) hx
  have lemma3 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∧ (b1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v0) → b0) → ((¬ b2) → b3) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ b1))) → (b3 → (v0 ∨ b1)) → (b4 → (v1 ∨ v0)) → (True ∧ b0) → (¬ (v0 ∧ b1)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b1 z)))) x) (iSub s (fun z => ((v0 z) ∨ (b1 z))) x) (iSub s (fun z => ((v1 z) ∨ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v0) → b0) → ((¬ b2) → b3) → (b0 → (¬ v0)) → (b1 → v1) → (b2 → (¬ (v0 ∧ b1))) → (b3 → (v0 ∨ b1)) → (b4 → (v1 ∨ v0)) → ((True ∧ b3) → b4) → ((True ∧ b0) → b2) → ((¬ b2) → (v0 ∧ b4)) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b1 z)))) x) (iSub s (fun z => ((v0 z) ∨ (b1 z))) x) (iSub s (fun z => ((v1 z) ∨ (v0 z))) x) (lemma1 x) (lemma3 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.meet (.var "A") (.interior (.join (.var "A") (.neg (.var "A")))))) (.meet (.var "A") (.interior (.join (.join (.var "A") (.neg (.var "A"))) (.var "A")))))) (.atom (.closed (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (cl (meet A (int (join A (neg A))))) (meet A (int (join (join A (neg A)) A)))) (closed A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => ((v0 z) ∨ (¬ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (b0 z))))
  let b2 : X → Prop := I s (fun z => (((v0 z) ∨ (¬ (v0 z))) ∨ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (v0 z)))
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((v0 z) ∨ (¬ (v0 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b1) → (v0 ∧ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ (v0 ∧ b0))) → (b2 → ((v0 ∨ (¬ v0)) ∨ v0)) → (b3 → (¬ v0)) → True → (v0 ∨ (¬ v0)) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b0 z)))) x) (iSub s (fun z => (((v0 z) ∨ (¬ (v0 z))) ∨ (v0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  have lemma2 : ∀ x, ((True ∧ (b0 x)) ∧ (b1 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b0 x)) ∧ (b1 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (¬ (v0 z)))))) (interior s (fun z => (¬ ((v0 z) ∧ (b0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b1) → (v0 ∧ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ (v0 ∧ b0))) → (b2 → ((v0 ∨ (¬ v0)) ∨ v0)) → (b3 → (¬ v0)) → ((True ∧ b0) ∧ b1) → (¬ v0) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b0 z)))) x) (iSub s (fun z => (((v0 z) ∨ (¬ (v0 z))) ∨ (v0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b1) → (v0 ∧ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ (v0 ∧ b0))) → (b2 → ((v0 ∨ (¬ v0)) ∨ v0)) → (b3 → (¬ v0)) → (True → b0) → (((True ∧ b0) ∧ b1) → b3) → ((¬ v0) → b3) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (b0 z)))) x) (iSub s (fun z => (((v0 z) ∨ (¬ (v0 z))) ∨ (v0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (lemma0 x) (lemma2 x)
#print axioms result2
end Case2
end Derived0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A"))))))) (.conj (.atom (.closed (.var "A"))) (.univ "B" .O (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 4200000 in
theorem result0 : conclusion.text = "(all A S (iff (all B S (sub (cl (meet A (int B))) (meet A (int (join B A))))) (and (closed A) (all B O (sub (cl (meet A B)) (int (join A B)))))))" ∧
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
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at aux0 aux1 aux2 ⊢
  intro v _
  constructor
  · intro h
    refine ⟨aux2 v trivial (h (fun z => v z ∨ (fun z => ¬ v z) z) trivial), ?_⟩
    intro w hw
    exact aux0 v trivial w hw (h w trivial)
  · intro h w _
    exact aux1 v trivial w trivial ⟨h.1, h.2 (I s w) (interior s w)⟩
#print axioms result0
end Case0
namespace Derived1
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .C (.imp (.atom (.sub (.join (.var "A") (.cl (.meet (.var "B") (.var "A")))) (.interior (.join (.var "A") (.cl (.var "B")))))) (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B C (imp (sub (join A (cl (meet B A))) (int (join A (cl B)))) (sub (cl (meet A B)) (int (join A B))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ ((v1 z) ∧ (v0 z))))
  let b2 : X → Prop := I s (fun z => ((v0 z) ∨ (¬ (b0 z))))
  let b3 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  let b4 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ ((v0 z) ∧ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v1 z) ∧ (v0 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v1) → b0) → ((v0 ∨ (¬ b1)) → b2) → (b0 → (¬ v1)) → (b1 → (¬ (v1 ∧ v0))) → (b2 → (v0 ∨ (¬ b0))) → (b3 → (¬ (v0 ∧ v1))) → (b4 → (v0 ∨ v1)) → (True ∧ b1) → (¬ (v0 ∧ v1)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) ((openTest s _).mp d1 x) (h0 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => ((v0 z) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (¬ (b0 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v1) → b0) → ((v0 ∨ (¬ b1)) → b2) → (b0 → (¬ v1)) → (b1 → (¬ (v1 ∧ v0))) → (b2 → (v0 ∨ (¬ b0))) → (b3 → (¬ (v0 ∧ v1))) → (b4 → (v0 ∨ v1)) → (True ∧ b2) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) ((openTest s _).mp d1 x) (h0 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ v1) → b0) → ((v0 ∨ (¬ b1)) → b2) → (b0 → (¬ v1)) → (b1 → (¬ (v1 ∧ v0))) → (b2 → (v0 ∨ (¬ b0))) → (b3 → (¬ (v0 ∧ v1))) → (b4 → (v0 ∨ v1)) → ((True ∧ b1) → b3) → ((True ∧ b2) → b4) → ((¬ b3) → b4) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) ((openTest s _).mp d1 x) (h0 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (lemma0 x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.opened (.var "A"))) (.atom (.sub (.cl (.meet (.var "A") (.cl (.var "B")))) (.interior (.join (.var "A") (.cl (.var "B"))))))) (.atom (.sub (.join (.var "A") (.cl (.meet (.var "B") (.var "A")))) (.interior (.join (.var "A") (.cl (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (and (open A) (sub (cl (meet A (cl B))) (int (join A (cl B))))) (sub (join A (cl (meet B A))) (int (join A (cl B)))))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z)))))
  let b3 : X → Prop := I s (fun z => ((v0 z) ∨ (¬ (b1 z))))
  let b4 : X → Prop := I s (fun z => (¬ ((v1 z) ∧ (v0 z))))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ ((v1 z) ∧ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → b0) → ((¬ b2) → b3) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (v0 ∧ (¬ b1)))) → (b3 → (v0 ∨ (¬ b1))) → (b4 → (¬ (v1 ∧ v0))) → (True ∧ b2) → (¬ (v1 ∧ v0)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) hx
  have lemma2 : ∀ x, (True ∧ (b0 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => ((v0 z) ∨ (¬ (b1 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → b0) → ((¬ b2) → b3) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (v0 ∧ (¬ b1)))) → (b3 → (v0 ∨ (¬ b1))) → (b4 → (¬ (v1 ∧ v0))) → (True ∧ b0) → (v0 ∨ (¬ b1)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → b0) → ((¬ b2) → b3) → (b0 → v0) → (b1 → (¬ v1)) → (b2 → (¬ (v0 ∧ (¬ b1)))) → (b3 → (v0 ∨ (¬ b1))) → (b4 → (¬ (v1 ∧ v0))) → ((True ∧ b2) → b4) → ((True ∧ b0) → b3) → ((v0 ∨ (¬ b4)) → b3) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (¬ ((v1 z) ∧ (v0 z)))) x) (lemma0 x) (lemma2 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.var "A") (.cl (.meet (.meet (.var "A") (.neg (.var "A"))) (.var "A")))) (.interior (.join (.var "A") (.cl (.meet (.var "A") (.neg (.var "A")))))))) (.atom (.opened (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (join A (cl (meet (meet A (neg A)) A))) (int (join A (cl (meet A (neg A)))))) (open A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (((v0 z) ∧ (¬ (v0 z))) ∧ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z)))))
  let b2 : X → Prop := I s (fun z => ((v0 z) ∨ (¬ (b1 z))))
  let b3 : X → Prop := I s (fun z => (v0 z))
  have lemma0 : ∀ x, True → b1 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∨ (¬ b0)) → b2) → (b0 → (¬ ((v0 ∧ (¬ v0)) ∧ v0))) → (b1 → (¬ (v0 ∧ (¬ v0)))) → (b2 → (v0 ∨ (¬ b1))) → (b3 → v0) → True → (¬ (v0 ∧ (¬ v0))) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (((v0 z) ∧ (¬ (v0 z))) ∧ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (v0 z)) x) hx
  have lemma2 : ∀ x, ((True ∧ (b1 x)) ∧ (b2 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b1 x)) ∧ (b2 x))) (A := fun z => (v0 z)) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))))) (interior s (fun z => ((v0 z) ∨ (¬ (b1 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∨ (¬ b0)) → b2) → (b0 → (¬ ((v0 ∧ (¬ v0)) ∧ v0))) → (b1 → (¬ (v0 ∧ (¬ v0)))) → (b2 → (v0 ∨ (¬ b1))) → (b3 → v0) → ((True ∧ b1) ∧ b2) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (((v0 z) ∧ (¬ (v0 z))) ∧ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∨ (¬ b0)) → b2) → (b0 → (¬ ((v0 ∧ (¬ v0)) ∧ v0))) → (b1 → (¬ (v0 ∧ (¬ v0)))) → (b2 → (v0 ∨ (¬ b1))) → (b3 → v0) → (True → b1) → (((True ∧ b1) ∧ b2) → b3) → (v0 → b3) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (((v0 z) ∧ (¬ (v0 z))) ∧ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x) (lemma2 x)
#print axioms result2
end Case2
end Derived1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.univ "B" .S (.atom (.sub (.join (.var "A") (.cl (.meet (.var "B") (.var "A")))) (.interior (.join (.var "A") (.cl (.var "B"))))))) (.conj (.atom (.opened (.var "A"))) (.univ "B" .C (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 4200000 in
theorem result1 : conclusion.text = "(all A S (iff (all B S (sub (join A (cl (meet B A))) (int (join A (cl B))))) (and (open A) (all B C (sub (cl (meet A B)) (int (join A B)))))))" ∧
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
  intro v _
  constructor
  · intro h
    refine ⟨aux2 v trivial (h (fun z => v z ∧ (fun z => ¬ v z) z) trivial), ?_⟩
    intro w hw
    exact aux0 v trivial w hw (h w trivial)
  · intro h w _
    exact aux1 v trivial w trivial ⟨h.1, h.2 (K s w) (closure s w)⟩
#print axioms result1
end Case1
