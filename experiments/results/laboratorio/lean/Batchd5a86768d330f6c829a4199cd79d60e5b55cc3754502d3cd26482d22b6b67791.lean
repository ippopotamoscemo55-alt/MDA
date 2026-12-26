import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Path0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (neg A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  intro x
  have step : ∀ (v0 : Prop), (v0 ↔ (¬ v0)) → (v0 → (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.neg (.var "A")))) (.atom (.sub (.cl (.var "A")) (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub A (neg A)) (sub (cl A) (int A))))" ∧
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
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (v0 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → True → (¬ v0) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → (True → b0) → ((¬ b0) → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.var "A")) (.interior (.var "A")))) (.atom (.opened (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (cl A) (int A)) (open A)))" ∧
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
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → v0) → (v0 → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x)
#print axioms result2
end Case2
end Path0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.opened (.var "A")))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (imp (same A (neg A)) (open A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path0.Case2.result2.2.2 s).2 v trivial ((Path0.Case1.result1.2.2 s).2 v trivial ((Path0.Case0.result0.2.2 s).2 v trivial hp)))
#print axioms result0
end Case0
namespace Path1
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (neg A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  intro x
  have step : ∀ (v0 : Prop), (v0 ↔ (¬ v0)) → (v0 → (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.neg (.var "A")))) (.atom (.sub (.cl (.var "A")) (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub A (neg A)) (sub (cl A) (int A))))" ∧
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
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (v0 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → True → (¬ v0) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → (True → b0) → ((¬ b0) → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.var "A")) (.interior (.var "A")))) (.atom (.closed (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (cl A) (int A)) (closed A)))" ∧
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
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → v0) → ((¬ v0) → b0) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x)
#print axioms result2
end Case2
end Path1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.closed (.var "A")))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (imp (same A (neg A)) (closed A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path1.Case2.result2.2.2 s).2 v trivial ((Path1.Case1.result1.2.2 s).2 v trivial ((Path1.Case0.result0.2.2 s).2 v trivial hp)))
#print axioms result1
end Case1
namespace Path2
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (neg A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  intro x
  have step : ∀ (v0 : Prop), (v0 ↔ (¬ v0)) → (v0 → (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.cl (.neg (.cl (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub A (neg A)) (sub A (cl (neg (cl A))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (¬ (¬ (b0 z)))))
  intro x
  have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (v0 → (¬ b1)) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.cl (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub A (cl (neg (cl A)))) (sub A (cl (neg A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (¬ (¬ (b0 z)))))
  let b2 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (¬ (b0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (v0 → (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ (¬ v0))) → (True ∧ b2) → (¬ (¬ (¬ b0))) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (v0 → (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ (¬ v0))) → ((True ∧ b2) → b1) → (v0 → (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma1 x)
#print axioms result2
end Case2
end Path2
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
theorem result2 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (cl (neg A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path2.Case2.result2.2.2 s).2 v trivial ((Path2.Case1.result1.2.2 s).2 v trivial ((Path2.Case0.result0.2.2 s).2 v trivial hp)))
#print axioms result2
end Case2
namespace Path3
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (neg A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  intro x
  have step : ∀ (v0 : Prop), (v0 ↔ (¬ v0)) → (v0 → (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.cl (.neg (.cl (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub A (neg A)) (sub A (cl (neg (cl A))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (¬ (¬ (b0 z)))))
  intro x
  have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (v0 → (¬ b1)) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.cl (.var "A")))))) (.atom (.sub (.cl (.interior (.cl (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub A (cl (neg (cl A)))) (sub (cl (int (cl A))) A)))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (¬ (¬ (b0 z)))))
  let b2 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (¬ (b0 z)))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ b0)) → (b3 → (¬ b2)) → (True ∧ b1) → (¬ v0) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma2 : ∀ x, (True ∧ (b2 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (¬ (b0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ b0)) → (b3 → (¬ b2)) → (True ∧ b2) → (¬ (¬ (¬ b0))) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma3 : ∀ x, True → b3 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (b2 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ b0)) → (b3 → (¬ b2)) → ((True ∧ b1) → b0) → ((True ∧ b2) → b1) → True → (¬ b2) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma1 x) (lemma2 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ b0)) → (b3 → (¬ b2)) → (True → b3) → ((¬ b3) → v0) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma3 x)
#print axioms result2
end Case2
end Path3
namespace Case3
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.cl (.interior (.cl (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
theorem result3 : conclusion.text = "(all A S (imp (same A (neg A)) (sub (cl (int (cl A))) A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path3.Case2.result2.2.2 s).2 v trivial ((Path3.Case1.result1.2.2 s).2 v trivial ((Path3.Case0.result0.2.2 s).2 v trivial hp)))
#print axioms result3
end Case3
namespace Path4
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (neg A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  intro x
  have step : ∀ (v0 : Prop), (v0 ↔ (¬ v0)) → (v0 → (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.neg (.var "A")))) (.atom (.sub (.cl (.var "A")) (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub A (neg A)) (sub (cl A) (int A))))" ∧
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
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (v0 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → True → (¬ v0) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → (True → b0) → ((¬ b0) → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.var "A")) (.interior (.var "A")))) (.atom (.opened (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (cl A) (int A)) (open (cl A))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ (b0 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ b0)) → (True ∧ b1) → (¬ b0) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ b0)) → ((True ∧ b1) → b2) → ((¬ b0) → b2) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (lemma0 x)
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.opened (.cl (.var "A")))) (.atom (.sub (.var "A") (.interior (.cl (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (imp (open (cl A)) (sub A (int (cl A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (v0 → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x)
#print axioms result3
end Case3
end Path4
namespace Case4
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.interior (.cl (.var "A")))))))
set_option maxHeartbeats 2400000 in
theorem result4 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (int (cl A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path4.Case3.result3.2.2 s).2 v trivial ((Path4.Case2.result2.2.2 s).2 v trivial ((Path4.Case1.result1.2.2 s).2 v trivial ((Path4.Case0.result0.2.2 s).2 v trivial hp))))
#print axioms result4
end Case4
namespace Path5
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (neg A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  intro x
  have step : ∀ (v0 : Prop), (v0 ↔ (¬ v0)) → (v0 → (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.neg (.var "A")))) (.atom (.sub (.cl (.var "A")) (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub A (neg A)) (sub (cl A) (int A))))" ∧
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
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (v0 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → True → (¬ v0) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → (True → b0) → ((¬ b0) → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.var "A")) (.interior (.var "A")))) (.atom (.closed (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (cl A) (int A)) (closed (int A))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (b1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ b1)) → (True ∧ b0) → (¬ b1) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ b1)) → ((True ∧ b0) → b2) → ((¬ b1) → b2) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) (lemma0 x)
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.closed (.interior (.var "A")))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (imp (closed (int A)) (sub (cl (int A)) A)))" ∧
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
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → ((¬ b1) → v0) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x)
#print axioms result3
end Case3
end Path5
namespace Case5
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))))
set_option maxHeartbeats 2400000 in
theorem result5 : conclusion.text = "(all A S (imp (same A (neg A)) (sub (cl (int A)) A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path5.Case3.result3.2.2 s).2 v trivial ((Path5.Case2.result2.2.2 s).2 v trivial ((Path5.Case1.result1.2.2 s).2 v trivial ((Path5.Case0.result0.2.2 s).2 v trivial hp))))
#print axioms result5
end Case5
namespace Path6
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (neg A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  intro x
  have step : ∀ (v0 : Prop), (v0 ↔ (¬ v0)) → (v0 → (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.neg (.var "A")))) (.atom (.sub (.cl (.var "A")) (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub A (neg A)) (sub (cl A) (int A))))" ∧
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
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (v0 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → True → (¬ v0) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → (True → b0) → ((¬ b0) → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.var "A")) (.interior (.var "A")))) (.atom (.opened (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (cl A) (int A)) (open (cl A))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ (b0 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ b0)) → (True ∧ b1) → (¬ b0) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ b0)) → ((True ∧ b1) → b2) → ((¬ b0) → b2) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (lemma0 x)
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.opened (.cl (.var "A")))) (.atom (.sub (.var "A") (.interior (.cl (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (imp (open (cl A)) (sub A (int (cl A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (v0 → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x)
#print axioms result3
end Case3
namespace Case4
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.interior (.cl (.var "A"))))) (.atom (.sub (.var "A") (.cl (.interior (.cl (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result4 : conclusion.text = "(all A S (imp (sub A (int (cl A))) (sub A (cl (int (cl A))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (v0 → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (v0 → (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x)
#print axioms result4
end Case4
end Path6
namespace Case6
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.cl (.interior (.cl (.var "A"))))))))
set_option maxHeartbeats 2400000 in
theorem result6 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (cl (int (cl A))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path6.Case4.result4.2.2 s).2 v trivial ((Path6.Case3.result3.2.2 s).2 v trivial ((Path6.Case2.result2.2.2 s).2 v trivial ((Path6.Case1.result1.2.2 s).2 v trivial ((Path6.Case0.result0.2.2 s).2 v trivial hp)))))
#print axioms result6
end Case6
namespace Path7
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (same A (neg A)) (sub A (neg A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  intro x
  have step : ∀ (v0 : Prop), (v0 ↔ (¬ v0)) → (v0 → (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.neg (.var "A")))) (.atom (.sub (.cl (.var "A")) (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub A (neg A)) (sub (cl A) (int A))))" ∧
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
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (v0 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → True → (¬ v0) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), (v0 → (¬ v0)) → (b0 → (¬ v0)) → (b1 → v0) → (True → b0) → ((¬ b0) → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.var "A")) (.interior (.var "A")))) (.atom (.closed (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (cl A) (int A)) (closed (int A))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (b1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ b1)) → (True ∧ b0) → (¬ b1) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → v0) → (b2 → (¬ b1)) → ((True ∧ b0) → b2) → ((¬ b1) → b2) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) (lemma0 x)
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.closed (.interior (.var "A")))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (imp (closed (int A)) (sub (cl (int A)) A)))" ∧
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
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → ((¬ b1) → v0) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x)
#print axioms result3
end Case3
namespace Case4
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.interior (.var "A"))) (.var "A"))) (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result4 : conclusion.text = "(all A S (imp (sub (cl (int A)) A) (sub (int (cl (int A))) A)))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b1) → v0) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b2 → v0) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x)
#print axioms result4
end Case4
end Path7
namespace Case7
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
theorem result7 : conclusion.text = "(all A S (imp (same A (neg A)) (sub (int (cl (int A))) A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path7.Case4.result4.2.2 s).2 v trivial ((Path7.Case3.result3.2.2 s).2 v trivial ((Path7.Case2.result2.2.2 s).2 v trivial ((Path7.Case1.result1.2.2 s).2 v trivial ((Path7.Case0.result0.2.2 s).2 v trivial hp)))))
#print axioms result7
end Case7
namespace Path8
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.closed (.interior (.var "A")))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (closed (int A)) (sub (cl (int A)) A)))" ∧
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
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → ((¬ b1) → v0) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.interior (.var "A"))) (.var "A"))) (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (cl (int A)) A) (sub (int (cl (int A))) A)))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b1) → v0) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b2 → v0) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x)
#print axioms result1
end Case1
end Path8
namespace Case8
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.closed (.interior (.var "A")))) (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
theorem result8 : conclusion.text = "(all A S (imp (closed (int A)) (sub (int (cl (int A))) A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path8.Case1.result1.2.2 s).2 v trivial ((Path8.Case0.result0.2.2 s).2 v trivial hp))
#print axioms result8
end Case8
namespace Path9
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.closed (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (sub A (cl (neg A))) (closed (int A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (v0 z))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (v0 → (¬ b0)) → (b0 → (¬ (¬ v0))) → (b1 → v0) → (b2 → (¬ b1)) → (True ∧ b1) → (¬ (¬ v0)) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) hx
  have lemma1 : ∀ x, True → b2 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (b1 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (v0 → (¬ b0)) → (b0 → (¬ (¬ v0))) → (b1 → v0) → (b2 → (¬ b1)) → ((True ∧ b1) → b0) → True → (¬ b1) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (v0 → (¬ b0)) → (b0 → (¬ (¬ v0))) → (b1 → v0) → (b2 → (¬ b1)) → (True → b2) → ((¬ b1) → b2) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.closed (.interior (.var "A")))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (closed (int A)) (sub (cl (int A)) A)))" ∧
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
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → ((¬ b1) → v0) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x)
#print axioms result1
end Case1
end Path9
namespace Case9
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))))
set_option maxHeartbeats 2400000 in
theorem result9 : conclusion.text = "(all A S (imp (sub A (cl (neg A))) (sub (cl (int A)) A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path9.Case1.result1.2.2 s).2 v trivial ((Path9.Case0.result0.2.2 s).2 v trivial hp))
#print axioms result9
end Case9
namespace Path10
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.closed (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (sub A (cl (neg A))) (closed (int A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (v0 z))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (v0 → (¬ b0)) → (b0 → (¬ (¬ v0))) → (b1 → v0) → (b2 → (¬ b1)) → (True ∧ b1) → (¬ (¬ v0)) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) hx
  have lemma1 : ∀ x, True → b2 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (b1 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), (v0 → (¬ b0)) → (b0 → (¬ (¬ v0))) → (b1 → v0) → (b2 → (¬ b1)) → ((True ∧ b1) → b0) → True → (¬ b1) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), (v0 → (¬ b0)) → (b0 → (¬ (¬ v0))) → (b1 → v0) → (b2 → (¬ b1)) → (True → b2) → ((¬ b1) → b2) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b1 z))) x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.closed (.interior (.var "A")))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (closed (int A)) (sub (cl (int A)) A)))" ∧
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
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → ((¬ b1) → v0) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x)
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.interior (.var "A"))) (.var "A"))) (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (cl (int A)) A) (sub (int (cl (int A))) A)))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((¬ b1) → v0) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b2 → v0) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x)
#print axioms result2
end Case2
end Path10
namespace Case10
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
theorem result10 : conclusion.text = "(all A S (imp (sub A (cl (neg A))) (sub (int (cl (int A))) A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path10.Case2.result2.2.2 s).2 v trivial ((Path10.Case1.result1.2.2 s).2 v trivial ((Path10.Case0.result0.2.2 s).2 v trivial hp)))
#print axioms result10
end Case10
namespace Path11
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.neg (.var "A")) (.cl (.var "A")))) (.atom (.opened (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (sub (neg A) (cl A)) (open (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  have lemma0 : ∀ x, True → b1 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (b0 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), ((¬ v0) → (¬ b0)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → True → (¬ b0) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ v0) → (¬ b0)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (True → b1) → ((¬ b0) → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.opened (.cl (.var "A")))) (.atom (.sub (.var "A") (.interior (.cl (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (open (cl A)) (sub A (int (cl A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (v0 → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x)
#print axioms result1
end Case1
end Path11
namespace Case11
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.neg (.var "A")) (.cl (.var "A")))) (.atom (.sub (.var "A") (.interior (.cl (.var "A")))))))
set_option maxHeartbeats 2400000 in
theorem result11 : conclusion.text = "(all A S (imp (sub (neg A) (cl A)) (sub A (int (cl A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v _ hp
  exact ((Path11.Case1.result1.2.2 s).2 v trivial ((Path11.Case0.result0.2.2 s).2 v trivial hp))
#print axioms result11
end Case11
