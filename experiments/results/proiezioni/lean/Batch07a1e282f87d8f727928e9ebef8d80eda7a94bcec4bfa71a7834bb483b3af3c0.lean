import Projection
import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Learn0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.cl (.var "A")) (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (join (int A) B) (meet (cl A) B)))))" ∧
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
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (True ∧ b2) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → ((True ∧ b2) → b0) → ((b2 ∨ v1) → ((¬ b1) ∧ v1)) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.neg (.var "A"))) (.meet (.cl (.var "A")) (.neg (.var "A"))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join (int A) (neg A)) (meet (cl A) (neg A))) (sub A (cl (neg A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ v0)) → ((¬ b1) ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ (¬ v0))) → (True ∧ b2) → v0 := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ v0)) → ((¬ b1) ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ (¬ v0))) → ((True ∧ b2) → b0) → (v0 → (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.neg (.var "A"))) (.meet (.cl (.var "A")) (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (join (int A) (neg A)) (meet (cl A) (neg A))) (sub (neg A) (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((b0 ∨ (¬ v0)) → ((¬ b1) ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ v0)) → ((¬ v0) → (¬ b1)) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x)
#print axioms result2
end Case2
end Learn0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.cl (.var "A")) (.var "B")))))))
set_option maxHeartbeats 3200000 in
theorem result0 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (join (int A) B) (meet (cl A) B)))))" ∧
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
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.cl (.var "A")) (.var "A")))) (.atom (.sub (.interior (.join (.cl (.var "A")) (.var "B"))) (.meet (.cl (.var "B")) (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (cl A) A)) (sub (int (join (cl A) B)) (meet (cl B) (join A B))))))" ∧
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
  let b2 : X → Prop := I s (fun z => ((¬ (b1 z)) ∨ (v1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (v1 z)))
  have lemma0 : ∀ x, ((True ∧ (b2 x)) ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b2 x)) ∧ (b3 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => ((¬ (b1 z)) ∨ (v1 z))))) (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ b1) → v0) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → ((¬ b1) ∨ v1)) → (b3 → (¬ v1)) → ((True ∧ b2) ∧ b3) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b1 z)) ∨ (v1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ b1) → v0) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → ((¬ b1) ∨ v1)) → (b3 → (¬ v1)) → (((True ∧ b2) ∧ b3) → b0) → (b2 → ((¬ b3) ∧ (v0 ∨ v1))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b1 z)) ∨ (v1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.cl (.var "A")) (.neg (.var "A")))) (.meet (.cl (.neg (.var "A"))) (.join (.var "A") (.neg (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (join (cl A) (neg A))) (meet (cl (neg A)) (join A (neg A)))) (sub A (cl (neg A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b1 : X → Prop := I s (fun z => ((¬ (b0 z)) ∨ (¬ (v0 z))))
  let b2 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma0 : ∀ x, True → b1 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((¬ (b0 z)) ∨ (¬ (v0 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (b1 → ((¬ b2) ∧ (v0 ∨ (¬ v0)))) → (b0 → (¬ v0)) → (b1 → ((¬ b0) ∨ (¬ v0))) → (b2 → (¬ (¬ v0))) → True → ((¬ b0) ∨ (¬ v0)) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (b1 → ((¬ b2) ∧ (v0 ∨ (¬ v0)))) → (b0 → (¬ v0)) → (b1 → ((¬ b0) ∨ (¬ v0))) → (b2 → (¬ (¬ v0))) → (True → b1) → (v0 → (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.cl (.var "A")) (.interior (.neg (.var "A"))))) (.meet (.cl (.interior (.neg (.var "A")))) (.join (.var "A") (.interior (.neg (.var "A"))))))) (.atom (.sub (.cl (.var "A")) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (int (join (cl A) (int (neg A)))) (meet (cl (int (neg A))) (join A (int (neg A))))) (sub (cl A) A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b1 : X → Prop := I s (fun z => ((¬ (b0 z)) ∨ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b0 z)))
  have lemma0 : ∀ x, True → b1 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((¬ (b0 z)) ∨ (b0 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (b1 → ((¬ b2) ∧ (v0 ∨ b0))) → (b0 → (¬ v0)) → (b1 → ((¬ b0) ∨ b0)) → (b2 → (¬ b0)) → True → ((¬ b0) ∨ b0) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (b0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (b1 → ((¬ b2) ∧ (v0 ∨ b0))) → (b0 → (¬ v0)) → (b1 → ((¬ b0) ∨ b0)) → (b2 → (¬ b0)) → (True → b1) → ((¬ b0) → v0) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (b0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (lemma0 x)
#print axioms result2
end Case2
end Learn1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.cl (.var "A")) (.var "A")))) (.univ "B" .S (.atom (.sub (.interior (.join (.cl (.var "A")) (.var "B"))) (.meet (.cl (.var "B")) (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 3200000 in
theorem result1 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (cl A) A)) (all B S (sub (int (join (cl A) B)) (meet (cl B) (join A B))))))" ∧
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
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (I s (fun z => ¬ v z)) trivial))⟩
#print axioms result1
end Case1
namespace Learn2
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.neg (.var "A")) (.cl (.var "A")))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))) (.atom (.sub (.join (.cl (.interior (.var "A"))) (.var "B")) (.meet (.cl (.var "A")) (.join (.var "B") (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub (neg A) (cl A)) (sub (cl (int A)) A)) (sub (join (cl (int A)) B) (meet (cl A) (join B A))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (v0 z))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → (¬ b0)) → ((¬ b2) → v0) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ b1)) → (((¬ b2) ∨ v1) → ((¬ b0) ∧ (v1 ∨ v0))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.cl (.interior (.var "A"))) (.neg (.var "A"))) (.meet (.cl (.var "A")) (.join (.neg (.var "A")) (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join (cl (int A)) (neg A)) (meet (cl A) (join (neg A) A))) (sub (neg A) (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (((¬ b1) ∨ (¬ v0)) → ((¬ b2) ∧ ((¬ v0) ∨ v0))) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → ((¬ v0) → (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.cl (.interior (.var "A"))) (.var "A")) (.meet (.cl (.var "A")) (.join (.var "A") (.var "A"))))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (join (cl (int A)) A) (meet (cl A) (join A A))) (sub (cl (int A)) A)))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (((¬ b1) ∨ v0) → ((¬ b2) ∧ (v0 ∨ v0))) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → ((¬ b1) → v0) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x)
#print axioms result2
end Case2
end Learn2
namespace Case2
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.neg (.var "A")) (.cl (.var "A")))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))) (.univ "B" .S (.atom (.sub (.join (.cl (.interior (.var "A"))) (.var "B")) (.meet (.cl (.var "A")) (.join (.var "B") (.var "A"))))))))
set_option maxHeartbeats 3200000 in
theorem result2 : conclusion.text = "(all A S (iff (and (sub (neg A) (cl A)) (sub (cl (int A)) A)) (all B S (sub (join (cl (int A)) B) (meet (cl A) (join B A))))))" ∧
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
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h v trivial))⟩
#print axioms result2
end Case2
namespace Learn3
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.var "A") (.interior (.cl (.var "A")))))) (.atom (.sub (.meet (.var "A") (.join (.var "B") (.interior (.var "A")))) (.meet (.interior (.cl (.var "A"))) (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub A (int (cl A)))) (sub (meet A (join B (int A))) (meet (int (cl A)) B)))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b3 : X → Prop := I s (fun z => (v0 z))
  have lemma0 : ∀ x, (True ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → (v0 → b2) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ b1)) → (b3 → v0) → (True ∧ b3) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → (v0 → b2) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ b1)) → (b3 → v0) → ((True ∧ b3) → b0) → ((v0 ∧ (v1 ∨ b3)) → (b2 ∧ v1)) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.var "A") (.join (.neg (.var "A")) (.interior (.var "A")))) (.meet (.interior (.cl (.var "A"))) (.neg (.var "A"))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (meet A (join (neg A) (int A))) (meet (int (cl A)) (neg A))) (sub A (cl (neg A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma0 : ∀ x, (True ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∧ ((¬ v0) ∨ b0)) → (b2 ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ b1)) → (b3 → (¬ (¬ v0))) → (True ∧ b3) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∧ ((¬ v0) ∨ b0)) → (b2 ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ b1)) → (b3 → (¬ (¬ v0))) → ((True ∧ b3) → b0) → (v0 → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.var "A") (.join (.var "A") (.interior (.var "A")))) (.meet (.interior (.cl (.var "A"))) (.var "A")))) (.atom (.sub (.var "A") (.interior (.cl (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (meet A (join A (int A))) (meet (int (cl A)) A)) (sub A (int (cl A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((v0 ∧ (v0 ∨ b0)) → (b2 ∧ v0)) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ b1)) → (v0 → b2) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x)
#print axioms result2
end Case2
end Learn3
namespace Case3
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.var "A") (.interior (.cl (.var "A")))))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.join (.var "B") (.interior (.var "A")))) (.meet (.interior (.cl (.var "A"))) (.var "B")))))))
set_option maxHeartbeats 3200000 in
theorem result3 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub A (int (cl A)))) (all B S (sub (meet A (join B (int A))) (meet (int (cl A)) B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn3.Case0.result0.2.2 s).2
  unfold Learn3.Case0.conclusion at law0
  have law1 := (Learn3.Case1.result1.2.2 s).2
  unfold Learn3.Case1.conclusion at law1
  have law2 := (Learn3.Case2.result2.2.2 s).2
  unfold Learn3.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h v trivial))⟩
#print axioms result3
end Case3
namespace Learn4
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.interior (.var "A")))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.meet (.var "B") (.join (.var "A") (.interior (.var "B")))) (.cl (.meet (.interior (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (int A)) (sub (neg A) (cl A))) (sub (meet B (join A (int B))) (cl (meet (int A) B))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (v1 z))
  let b3 : X → Prop := I s (fun z => (¬ ((b0 z) ∧ (v1 z))))
  have lemma0 : ∀ x, ((True ∧ (b2 x)) ∧ (b3 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b2 x)) ∧ (b3 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (v1 z)))) (interior s (fun z => (¬ ((b0 z) ∧ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → b0) → ((¬ v0) → (¬ b1)) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → v1) → (b3 → (¬ (b0 ∧ v1))) → ((True ∧ b2) ∧ b3) → (¬ v0) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((b0 z) ∧ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → b0) → ((¬ v0) → (¬ b1)) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → v1) → (b3 → (¬ (b0 ∧ v1))) → (((True ∧ b2) ∧ b3) → b1) → ((v1 ∧ (v0 ∨ b2)) → (¬ b3)) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ ((b0 z) ∧ (v1 z)))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.cl (.neg (.var "A"))) (.join (.var "A") (.interior (.cl (.neg (.var "A")))))) (.cl (.meet (.interior (.var "A")) (.cl (.neg (.var "A"))))))) (.atom (.sub (.var "A") (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (meet (cl (neg A)) (join A (int (cl (neg A))))) (cl (meet (int A) (cl (neg A))))) (sub A (int A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (v0 z))
  let b3 : X → Prop := I s (fun z => (¬ ((b2 z) ∧ (¬ (b0 z)))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (((¬ b0) ∧ (v0 ∨ b1)) → (¬ b3)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ (b2 ∧ (¬ b0)))) → (True ∧ b0) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b2 z) ∧ (¬ (b0 z))))) x) hx
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (((¬ b0) ∧ (v0 ∨ b1)) → (¬ b3)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ (b2 ∧ (¬ b0)))) → (True ∧ b2) → (¬ (¬ v0)) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b2 z) ∧ (¬ (b0 z))))) x) hx
  have lemma3 : ∀ x, True → b3 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ ((b2 z) ∧ (¬ (b0 z))))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (((¬ b0) ∧ (v0 ∨ b1)) → (¬ b3)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ (b2 ∧ (¬ b0)))) → ((True ∧ b2) → b0) → True → (¬ (b2 ∧ (¬ b0))) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b2 z) ∧ (¬ (b0 z))))) x) (lemma1 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), (((¬ b0) ∧ (v0 ∨ b1)) → (¬ b3)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ (b2 ∧ (¬ b0)))) → ((True ∧ b0) → b2) → (True → b3) → (v0 → b2) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b2 z) ∧ (¬ (b0 z))))) x) (lemma0 x) (lemma3 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.neg (.var "A")) (.join (.var "A") (.interior (.neg (.var "A"))))) (.cl (.meet (.interior (.var "A")) (.neg (.var "A")))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (meet (neg A) (join A (int (neg A)))) (cl (meet (int A) (neg A)))) (sub (neg A) (cl A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b1 : X → Prop := I s (fun z => (v0 z))
  let b2 : X → Prop := I s (fun z => (¬ ((b1 z) ∧ (¬ (v0 z)))))
  have lemma0 : ∀ x, True → b2 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ ((b1 z) ∧ (¬ (v0 z))))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (((¬ v0) ∧ (v0 ∨ b0)) → (¬ b2)) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ (b1 ∧ (¬ v0)))) → True → (¬ (b1 ∧ (¬ v0))) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b1 z) ∧ (¬ (v0 z))))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (((¬ v0) ∧ (v0 ∨ b0)) → (¬ b2)) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ (b1 ∧ (¬ v0)))) → (True → b2) → ((¬ v0) → (¬ b0)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b1 z) ∧ (¬ (v0 z))))) x) (lemma0 x)
#print axioms result2
end Case2
end Learn4
namespace Case4
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.interior (.var "A")))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.meet (.var "B") (.join (.var "A") (.interior (.var "B")))) (.cl (.meet (.interior (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 3200000 in
theorem result4 : conclusion.text = "(all A S (iff (and (sub A (int A)) (sub (neg A) (cl A))) (all B S (sub (meet B (join A (int B))) (cl (meet (int A) B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn4.Case0.result0.2.2 s).2
  unfold Learn4.Case0.conclusion at law0
  have law1 := (Learn4.Case1.result1.2.2 s).2
  unfold Learn4.Case1.conclusion at law1
  have law2 := (Learn4.Case2.result2.2.2 s).2
  unfold Learn4.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (K s (fun z => ¬ v z)) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result4
end Case4
namespace Learn5
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.cl (.meet (.var "A") (.cl (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (int (join A B)) (cl (meet A (cl B)))))))" ∧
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
  let b2 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b4 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (¬ (b3 z)))))
  have lemma1 : ∀ x, ((True ∧ (b2 x)) ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b2 x)) ∧ (b3 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (v1 z))))) (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ v1)) → (b4 → (¬ (v0 ∧ (¬ b3)))) → ((True ∧ b2) ∧ b3) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b3 z))))) x) hx
  have lemma2 : ∀ x, ((True ∧ (b2 x)) ∧ (b4 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b2 x)) ∧ (b4 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (v1 z))))) (interior s (fun z => (¬ ((v0 z) ∧ (¬ (b3 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ v1)) → (b4 → (¬ (v0 ∧ (¬ b3)))) → (((True ∧ b2) ∧ b3) → b0) → ((True ∧ b2) ∧ b4) → (¬ v0) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b3 z))))) x) (lemma1 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ v1)) → (b4 → (¬ (v0 ∧ (¬ b3)))) → (((True ∧ b2) ∧ b4) → b1) → (b2 → (¬ b4)) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b3 z))))) x) (lemma2 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.var "A") (.neg (.var "A")))) (.cl (.meet (.var "A") (.cl (.neg (.var "A"))))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (join A (neg A))) (cl (meet A (cl (neg A))))) (sub A (cl (neg A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z)))))
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((v0 z) ∨ (¬ (v0 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ (¬ v0))) → (b2 → (¬ (v0 ∧ (¬ b1)))) → True → (v0 ∨ (¬ v0)) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) x) hx
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ (¬ v0))) → (b2 → (¬ (v0 ∧ (¬ b1)))) → (True ∧ b1) → (¬ (v0 ∧ (¬ b1))) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ (¬ v0))) → (b2 → (¬ (v0 ∧ (¬ b1)))) → (True → b0) → ((True ∧ b1) → b2) → (v0 → (¬ b1)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) x) (lemma0 x) (lemma1 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.var "A") (.neg (.var "A")))) (.cl (.meet (.var "A") (.cl (.neg (.var "A"))))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (int (join A (neg A))) (cl (meet A (cl (neg A))))) (sub (neg A) (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z)))))
  let b3 : X → Prop := I s (fun z => (¬ (v0 z)))
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((v0 z) ∨ (¬ (v0 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ (¬ v0))) → (b2 → (¬ (v0 ∧ (¬ b1)))) → (b3 → (¬ v0)) → True → (v0 ∨ (¬ v0)) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  have lemma2 : ∀ x, (True ∧ (b3 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ (¬ v0))) → (b2 → (¬ (v0 ∧ (¬ b1)))) → (b3 → (¬ v0)) → (True ∧ b3) → (¬ (v0 ∧ (¬ b1))) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ (¬ v0))) → (b2 → (¬ (v0 ∧ (¬ b1)))) → (b3 → (¬ v0)) → (True → b0) → ((True ∧ b3) → b2) → ((¬ v0) → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b1 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) (lemma0 x) (lemma2 x)
#print axioms result2
end Case2
end Learn5
namespace Case5
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.cl (.meet (.var "A") (.cl (.var "B")))))))))
set_option maxHeartbeats 3200000 in
theorem result5 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (int (join A B)) (cl (meet A (cl B)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn5.Case0.result0.2.2 s).2
  unfold Learn5.Case0.conclusion at law0
  have law1 := (Learn5.Case1.result1.2.2 s).2
  unfold Learn5.Case1.conclusion at law1
  have law2 := (Learn5.Case2.result2.2.2 s).2
  unfold Learn5.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result5
end Case5
namespace Learn6
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.cl (.meet (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (int (join A B)) (cl (meet (cl A) B))))))" ∧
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
  let b2 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  let b3 : X → Prop := I s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z))))
  have lemma0 : ∀ x, ((True ∧ (b2 x)) ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b2 x)) ∧ (b3 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (v1 z))))) (interior s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ ((¬ b1) ∧ v1))) → ((True ∧ b2) ∧ b3) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ ((¬ b1) ∧ v1))) → (((True ∧ b2) ∧ b3) → b0) → (b2 → (¬ b3)) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z)))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.var "A") (.neg (.var "A")))) (.cl (.meet (.cl (.var "A")) (.neg (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (join A (neg A))) (cl (meet (cl A) (neg A)))) (sub A (cl (neg A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z)))))
  let b3 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((v0 z) ∨ (¬ (v0 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → (b3 → (¬ (¬ v0))) → True → (v0 ∨ (¬ v0)) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  have lemma2 : ∀ x, (True ∧ (b3 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → (b3 → (¬ (¬ v0))) → (True ∧ b3) → (¬ ((¬ b1) ∧ (¬ v0))) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → (b3 → (¬ (¬ v0))) → (True → b0) → ((True ∧ b3) → b2) → (v0 → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma0 x) (lemma2 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.var "A") (.neg (.var "A")))) (.cl (.meet (.cl (.var "A")) (.neg (.var "A")))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (int (join A (neg A))) (cl (meet (cl A) (neg A)))) (sub (neg A) (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z)))))
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((v0 z) ∨ (¬ (v0 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → True → (v0 ∨ (¬ v0)) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) hx
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → (True ∧ b1) → (¬ ((¬ b1) ∧ (¬ v0))) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (b0 → (¬ b2)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → (True → b0) → ((True ∧ b1) → b2) → ((¬ v0) → (¬ b1)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) (lemma0 x) (lemma1 x)
#print axioms result2
end Case2
end Learn6
namespace Case6
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.cl (.meet (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 3200000 in
theorem result6 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (int (join A B)) (cl (meet (cl A) B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn6.Case0.result0.2.2 s).2
  unfold Learn6.Case0.conclusion at law0
  have law1 := (Learn6.Case1.result1.2.2 s).2
  unfold Learn6.Case1.conclusion at law1
  have law2 := (Learn6.Case2.result2.2.2 s).2
  unfold Learn6.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result6
end Case6
namespace Learn7
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.meet (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (int (join A B)) (meet (cl A) (cl B))))))" ∧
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
  let b2 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (v1 z)))
  have lemma0 : ∀ x, ((True ∧ (b2 x)) ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b2 x)) ∧ (b3 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (v1 z))))) (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ v1)) → ((True ∧ b2) ∧ b3) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ v1)) → (((True ∧ b2) ∧ b3) → b0) → (b2 → ((¬ b1) ∧ (¬ b3))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.var "A") (.neg (.var "A")))) (.meet (.cl (.var "A")) (.cl (.neg (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (join A (neg A))) (meet (cl A) (cl (neg A)))) (sub A (cl (neg A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((v0 z) ∨ (¬ (v0 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (b0 → ((¬ b1) ∧ (¬ b2))) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ (¬ v0))) → True → (v0 ∨ (¬ v0)) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (b0 → ((¬ b1) ∧ (¬ b2))) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ (¬ v0))) → (True → b0) → (v0 → (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.var "A") (.neg (.var "A")))) (.meet (.cl (.var "A")) (.cl (.neg (.var "A")))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (int (join A (neg A))) (meet (cl A) (cl (neg A)))) (sub (neg A) (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((v0 z) ∨ (¬ (v0 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (b0 → ((¬ b1) ∧ (¬ b2))) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ (¬ v0))) → True → (v0 ∨ (¬ v0)) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (b0 → ((¬ b1) ∧ (¬ b2))) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (b2 → (¬ (¬ v0))) → (True → b0) → ((¬ v0) → (¬ b1)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma0 x)
#print axioms result2
end Case2
end Learn7
namespace Case7
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.meet (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 3200000 in
theorem result7 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (int (join A B)) (meet (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn7.Case0.result0.2.2 s).2
  unfold Learn7.Case0.conclusion at law0
  have law1 := (Learn7.Case1.result1.2.2 s).2
  unfold Learn7.Case1.conclusion at law1
  have law2 := (Learn7.Case2.result2.2.2 s).2
  unfold Learn7.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result7
end Case7
namespace Learn8
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.cl (.meet (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (join (int A) B) (cl (meet (cl A) B))))))" ∧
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
  let b3 : X → Prop := I s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z))))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ ((¬ b1) ∧ v1))) → (True ∧ b2) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ ((¬ b1) ∧ v1))) → ((True ∧ b2) → b0) → ((b2 ∨ v1) → (¬ b3)) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (v1 z)))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.neg (.var "A"))) (.cl (.meet (.cl (.var "A")) (.neg (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join (int A) (neg A)) (cl (meet (cl A) (neg A)))) (sub A (cl (neg A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z)))))
  let b3 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((b0 ∨ (¬ v0)) → (¬ b2)) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → (b3 → (¬ (¬ v0))) → (True ∧ b0) → (¬ ((¬ b1) ∧ (¬ v0))) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  have lemma3 : ∀ x, (True ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((b0 ∨ (¬ v0)) → (¬ b2)) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → (b3 → (¬ (¬ v0))) → (True ∧ b3) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((b0 ∨ (¬ v0)) → (¬ b2)) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → (b3 → (¬ (¬ v0))) → ((True ∧ b0) → b2) → ((True ∧ b3) → b0) → (v0 → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma0 x) (lemma3 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.neg (.var "A"))) (.cl (.meet (.cl (.var "A")) (.neg (.var "A")))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (join (int A) (neg A)) (cl (meet (cl A) (neg A)))) (sub (neg A) (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z)))))
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ v0)) → (¬ b2)) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → (True ∧ b1) → (¬ ((¬ b1) ∧ (¬ v0))) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ v0)) → (¬ b2)) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ ((¬ b1) ∧ (¬ v0)))) → ((True ∧ b1) → b2) → ((¬ v0) → (¬ b1)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((¬ (b1 z)) ∧ (¬ (v0 z))))) x) (lemma1 x)
#print axioms result2
end Case2
end Learn8
namespace Case8
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.cl (.meet (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 3200000 in
theorem result8 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (join (int A) B) (cl (meet (cl A) B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn8.Case0.result0.2.2 s).2
  unfold Learn8.Case0.conclusion at law0
  have law1 := (Learn8.Case1.result1.2.2 s).2
  unfold Learn8.Case1.conclusion at law1
  have law2 := (Learn8.Case2.result2.2.2 s).2
  unfold Learn8.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result8
end Case8
namespace Learn9
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (join (int A) B) (meet (cl A) (cl B))))))" ∧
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
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ v1)) → ((True ∧ b2) → b0) → ((b2 ∨ v1) → ((¬ b1) ∧ (¬ b3))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v1 z))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.neg (.var "A"))) (.meet (.cl (.var "A")) (.cl (.neg (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join (int A) (neg A)) (meet (cl A) (cl (neg A)))) (sub A (cl (neg A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ v0)) → ((¬ b1) ∧ (¬ b2))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ (¬ v0))) → (True ∧ b2) → v0 := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ v0)) → ((¬ b1) ∧ (¬ b2))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ (¬ v0))) → ((True ∧ b2) → b0) → (v0 → (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma1 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.neg (.var "A"))) (.meet (.cl (.var "A")) (.cl (.neg (.var "A")))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (join (int A) (neg A)) (meet (cl A) (cl (neg A)))) (sub (neg A) (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ v0)) → ((¬ b1) ∧ (¬ b2))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ (¬ v0))) → ((¬ v0) → (¬ b1)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x)
#print axioms result2
end Case2
end Learn9
namespace Case9
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.cl (.var "A")) (.cl (.var "B"))))))))
set_option maxHeartbeats 3200000 in
theorem result9 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (join (int A) B) (meet (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn9.Case0.result0.2.2 s).2
  unfold Learn9.Case0.conclusion at law0
  have law1 := (Learn9.Case1.result1.2.2 s).2
  unfold Learn9.Case1.conclusion at law1
  have law2 := (Learn9.Case2.result2.2.2 s).2
  unfold Learn9.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result9
end Case9
namespace Learn10
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.join (.cl (.interior (.var "A"))) (.var "B")) (.meet (.cl (.var "A")) (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (join (cl (int A)) B) (meet (cl A) B)))))" ∧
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
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ b2)) → (True ∧ b2) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma1 : ∀ x, True → b3 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (b2 z))) s.total
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ b2)) → ((True ∧ b2) → b0) → True → (¬ b2) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ b2)) → (True → b3) → (((¬ b3) ∨ v1) → ((¬ b1) ∧ v1)) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.cl (.interior (.var "A"))) (.neg (.var "A"))) (.meet (.cl (.var "A")) (.neg (.var "A"))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join (cl (int A)) (neg A)) (meet (cl A) (neg A))) (sub A (cl (neg A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma1 : ∀ x, (True ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (((¬ b1) ∨ (¬ v0)) → ((¬ b2) ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → (b3 → (¬ (¬ v0))) → (True ∧ b3) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), (((¬ b1) ∨ (¬ v0)) → ((¬ b2) ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → (b3 → (¬ (¬ v0))) → ((True ∧ b3) → b0) → (v0 → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma1 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.cl (.interior (.var "A"))) (.neg (.var "A"))) (.meet (.cl (.var "A")) (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (join (cl (int A)) (neg A)) (meet (cl A) (neg A))) (sub (neg A) (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (((¬ b1) ∨ (¬ v0)) → ((¬ b2) ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → ((¬ v0) → (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x)
#print axioms result2
end Case2
end Learn10
namespace Case10
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.join (.cl (.interior (.var "A"))) (.var "B")) (.meet (.cl (.var "A")) (.var "B")))))))
set_option maxHeartbeats 3200000 in
theorem result10 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (join (cl (int A)) B) (meet (cl A) B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn10.Case0.result0.2.2 s).2
  unfold Learn10.Case0.conclusion at law0
  have law1 := (Learn10.Case1.result1.2.2 s).2
  unfold Learn10.Case1.conclusion at law1
  have law2 := (Learn10.Case2.result2.2.2 s).2
  unfold Learn10.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result10
end Case10
namespace Learn11
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.interior (.cl (.var "A"))) (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (sub (join (int A) B) (meet (int (cl A)) B)))))" ∧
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
  let b3 : X → Prop := I s (fun z => (¬ (b1 z)))
  have lemma0 : ∀ x, True → b3 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (b1 z))) s.total
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ b1)) → True → (¬ b1) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ b1)) → (True ∧ b2) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b0)) → ((¬ v0) → (¬ b1)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ v0)) → (b2 → v0) → (b3 → (¬ b1)) → (True → b3) → ((True ∧ b2) → b0) → ((b2 ∨ v1) → (b3 ∧ v1)) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) (lemma0 x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.neg (.var "A"))) (.meet (.interior (.cl (.var "A"))) (.neg (.var "A"))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join (int A) (neg A)) (meet (int (cl A)) (neg A))) (sub A (cl (neg A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma1 : ∀ x, (True ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((b0 ∨ (¬ v0)) → (b2 ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ b1)) → (b3 → (¬ (¬ v0))) → (True ∧ b3) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((b0 ∨ (¬ v0)) → (b2 ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ b1)) → (b3 → (¬ (¬ v0))) → ((True ∧ b3) → b0) → (v0 → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma1 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.neg (.var "A"))) (.meet (.interior (.cl (.var "A"))) (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (join (int A) (neg A)) (meet (int (cl A)) (neg A))) (sub (neg A) (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ v0)) → (b2 ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ b1)) → ((¬ v0) → (¬ b1)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x)
#print axioms result2
end Case2
end Learn11
namespace Case11
def conclusion : Formula := (.univ "A" .S (.iff (.conj (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.interior (.cl (.var "A"))) (.var "B")))))))
set_option maxHeartbeats 3200000 in
theorem result11 : conclusion.text = "(all A S (iff (and (sub A (cl (neg A))) (sub (neg A) (cl A))) (all B S (sub (join (int A) B) (meet (int (cl A)) B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have law0 := (Learn11.Case0.result0.2.2 s).2
  unfold Learn11.Case0.conclusion at law0
  have law1 := (Learn11.Case1.result1.2.2 s).2
  unfold Learn11.Case1.conclusion at law1
  have law2 := (Learn11.Case2.result2.2.2 s).2
  unfold Learn11.Case2.conclusion at law2
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at law0 law1 law2 ⊢
  intro v _
  constructor
  · intro h w hw; exact law0 v trivial w hw h
  · intro h; exact ⟨(law1 v trivial (h (fun z => ¬ v z) trivial)), (law2 v trivial (h (fun z => ¬ v z) trivial))⟩
#print axioms result11
end Case11
