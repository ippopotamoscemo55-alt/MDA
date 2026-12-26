import Projection
import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Learn0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.cl (.join (.interior (.var "A")) (.var "B"))) (.meet (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (cl (join (int A) B)) (meet (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (v0 z))
  let b3 : X → Prop := I s (fun z => (¬ ((b2 z) ∨ (v1 z))))
  let b4 : X → Prop := I s (fun z => (¬ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ (b2 ∨ v1))) → (b4 → (¬ v1)) → (True ∧ b2) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b2 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (v1 z))) x) hx
  have lemma2 : ∀ x, (True ∧ (b4 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b4 x))) (A := fun z => (¬ ((b2 z) ∨ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ (b2 ∨ v1))) → (b4 → (¬ v1)) → ((True ∧ b2) → b0) → (True ∧ b4) → (¬ (b2 ∨ v1)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b2 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (v1 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ (b2 ∨ v1))) → (b4 → (¬ v1)) → ((True ∧ b4) → b3) → ((¬ b3) → ((¬ b1) ∧ (¬ b4))) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b2 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (v1 z))) x) (lemma2 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.join (.interior (.var "A")) (.neg (.var "A")))) (.meet (.cl (.var "A")) (.cl (.neg (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (cl (join (int A) (neg A))) (meet (cl A) (cl (neg A)))) (sub A (cl (neg A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (¬ ((b0 z) ∨ (¬ (v0 z)))))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ ((b0 z) ∨ (¬ (v0 z)))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b1) → ((¬ b2) ∧ (¬ b3))) → (b0 → v0) → (b1 → (¬ (b0 ∨ (¬ v0)))) → (b2 → (¬ v0)) → (b3 → (¬ (¬ v0))) → (True ∧ b1) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b0 z) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b1) → ((¬ b2) ∧ (¬ b3))) → (b0 → v0) → (b1 → (¬ (b0 ∨ (¬ v0)))) → (b2 → (¬ v0)) → (b3 → (¬ (¬ v0))) → ((True ∧ b1) → b0) → (v0 → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b0 z) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma1 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.join (.interior (.var "A")) (.neg (.var "A")))) (.meet (.cl (.var "A")) (.cl (.neg (.var "A")))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (cl (join (int A) (neg A))) (meet (cl A) (cl (neg A)))) (sub (neg A) (cl A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (¬ ((b0 z) ∨ (¬ (v0 z)))))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b1) → ((¬ b2) ∧ (¬ b3))) → (b0 → v0) → (b1 → (¬ (b0 ∨ (¬ v0)))) → (b2 → (¬ v0)) → (b3 → (¬ (¬ v0))) → ((¬ v0) → (¬ b2)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b0 z) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x)
#print axioms result2
end Case2
end Learn0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.cl (.join (.interior (.var "A")) (.var "B"))) (.meet (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 3200000 in
theorem result0 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (cl (join (int A) B)) (meet (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn0.Case0.result0.2.2 s).2
  unfold Learn0.Case0.conclusion at law0
  have law1 := (Learn0.Case1.result1.2.2 s).2
  unfold Learn0.Case1.conclusion at law1
  have law2 := (Learn0.Case2.result2.2.2 s).2
  unfold Learn0.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result0
end Case0
namespace Learn1
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.join (.interior (.var "A")) (.cl (.var "B"))) (.cl (.meet (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (join (int A) (cl B)) (cl (meet (cl A) B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (v0 z))
  let b3 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b4 : X → Prop := I s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z))))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ v1)) → (b4 → (¬ ((¬ b1) ∧ v1))) → (True ∧ b2) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z)))) x) hx
  have lemma2 : ∀ x, (True ∧ (b4 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b4 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ v1)) → (b4 → (¬ ((¬ b1) ∧ v1))) → (True ∧ b4) → (¬ v1) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ v1)) → (b4 → (¬ ((¬ b1) ∧ v1))) → ((True ∧ b2) → b0) → ((True ∧ b4) → b3) → ((b2 ∨ (¬ b3)) → (¬ b4)) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z)))) x) (lemma0 x) (lemma2 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.cl (.neg (.var "A")))) (.cl (.meet (.cl (.var "A")) (.neg (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join (int A) (cl (neg A))) (cl (meet (cl A) (neg A)))) (sub A (cl (neg A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ ((¬ (b2 z)) ∧ (¬ (v0 z)))))
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((b0 ∨ (¬ b1)) → (¬ b3)) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (¬ v0)) → (b3 → (¬ ((¬ b2) ∧ (¬ v0)))) → (True ∧ b1) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b2 z)) ∧ (¬ (v0 z))))) x) hx
  have lemma2 : ∀ x, (True ∧ (b1 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ ((¬ (b2 z)) ∧ (¬ (v0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((b0 ∨ (¬ b1)) → (¬ b3)) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (¬ v0)) → (b3 → (¬ ((¬ b2) ∧ (¬ v0)))) → (True ∧ b1) → (¬ ((¬ b2) ∧ (¬ v0))) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b2 z)) ∧ (¬ (v0 z))))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((b0 ∨ (¬ b1)) → (¬ b3)) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (¬ v0)) → (b3 → (¬ ((¬ b2) ∧ (¬ v0)))) → ((True ∧ b1) → b0) → ((True ∧ b1) → b3) → (v0 → (¬ b1)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b2 z)) ∧ (¬ (v0 z))))) x) (lemma1 x) (lemma2 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.cl (.neg (.var "A")))) (.cl (.meet (.cl (.var "A")) (.neg (.var "A")))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (join (int A) (cl (neg A))) (cl (meet (cl A) (neg A)))) (sub (neg A) (cl A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ ((¬ (b2 z)) ∧ (¬ (v0 z)))))
  have lemma3 : ∀ x, (True ∧ (b2 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ ((¬ (b2 z)) ∧ (¬ (v0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((b0 ∨ (¬ b1)) → (¬ b3)) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (¬ v0)) → (b3 → (¬ ((¬ b2) ∧ (¬ v0)))) → (True ∧ b2) → (¬ ((¬ b2) ∧ (¬ v0))) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b2 z)) ∧ (¬ (v0 z))))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((b0 ∨ (¬ b1)) → (¬ b3)) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (¬ v0)) → (b3 → (¬ ((¬ b2) ∧ (¬ v0)))) → ((True ∧ b2) → b3) → ((¬ v0) → (¬ b2)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b2 z)) ∧ (¬ (v0 z))))) x) (lemma3 x)
#print axioms result2
end Case2
end Learn1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.join (.interior (.var "A")) (.cl (.var "B"))) (.cl (.meet (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 3200000 in
theorem result1 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (join (int A) (cl B)) (cl (meet (cl A) B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn1.Case0.result0.2.2 s).2
  unfold Learn1.Case0.conclusion at law0
  have law1 := (Learn1.Case1.result1.2.2 s).2
  unfold Learn1.Case1.conclusion at law1
  have law2 := (Learn1.Case2.result2.2.2 s).2
  unfold Learn1.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result1
end Case1
namespace Learn2
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.join (.interior (.var "A")) (.cl (.var "B"))) (.meet (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (join (int A) (cl B)) (meet (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (v0 z))
  let b3 : X → Prop := I s (fun z => (¬ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ v1)) → (True ∧ b2) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ v1)) → ((True ∧ b2) → b0) → ((b2 ∨ (¬ b3)) → ((¬ b1) ∧ (¬ b3))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.cl (.neg (.var "A")))) (.meet (.cl (.var "A")) (.cl (.neg (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join (int A) (cl (neg A))) (meet (cl A) (cl (neg A)))) (sub A (cl (neg A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ b1)) → ((¬ b2) ∧ (¬ b1))) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (¬ v0)) → (True ∧ b1) → v0 := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ b1)) → ((¬ b2) ∧ (¬ b1))) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (¬ v0)) → ((True ∧ b1) → b0) → (v0 → (¬ b1)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (lemma1 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.cl (.neg (.var "A")))) (.meet (.cl (.var "A")) (.cl (.neg (.var "A")))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (join (int A) (cl (neg A))) (meet (cl A) (cl (neg A)))) (sub (neg A) (cl A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ b1)) → ((¬ b2) ∧ (¬ b1))) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (¬ v0)) → ((¬ v0) → (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x)
#print axioms result2
end Case2
end Learn2
namespace Case2
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.join (.interior (.var "A")) (.cl (.var "B"))) (.meet (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 3200000 in
theorem result2 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (join (int A) (cl B)) (meet (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn2.Case0.result0.2.2 s).2
  unfold Learn2.Case0.conclusion at law0
  have law1 := (Learn2.Case1.result1.2.2 s).2
  unfold Learn2.Case1.conclusion at law1
  have law2 := (Learn2.Case2.result2.2.2 s).2
  unfold Learn2.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result2
end Case2
