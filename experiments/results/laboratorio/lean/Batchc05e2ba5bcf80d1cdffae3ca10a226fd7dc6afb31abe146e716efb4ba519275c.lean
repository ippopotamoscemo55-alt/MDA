import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Support0
namespace Case0
def conclusion : Formula := (.univ "A" .C (.univ "B" .S (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.join (.var "A") (.interior (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A C (all B S (sub (int (join A B)) (join A (int B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b1 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  let b2 : X → Prop := I s (fun z => (v1 z))
  have lemma0 : ∀ x, ((True ∧ (b0 x)) ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b0 x)) ∧ (b1 x))) (A := fun z => (v1 z)) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z))))) (interior s (fun z => ((v0 z) ∨ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → b0) → (b0 → (¬ v0)) → (b1 → (v0 ∨ v1)) → (b2 → v1) → ((True ∧ b0) ∧ b1) → v1 := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) ((openTest s _).mp d0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (v1 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ v0) → b0) → (b0 → (¬ v0)) → (b1 → (v0 ∨ v1)) → (b2 → v1) → (((True ∧ b0) ∧ b1) → b2) → (b1 → (v0 ∨ b2)) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) ((openTest s _).mp d0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (v1 z)) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.var "A") (.neg (.var "A")))) (.join (.var "A") (.interior (.neg (.var "A")))))) (.atom (.closed (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (join A (neg A))) (join A (int (neg A)))) (closed A)))" ∧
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
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((v0 z) ∨ (¬ (v0 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), (b0 → (v0 ∨ b1)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → True → (v0 ∨ (¬ v0)) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), (b0 → (v0 ∨ b1)) → (b0 → (v0 ∨ (¬ v0))) → (b1 → (¬ v0)) → (True → b0) → ((¬ v0) → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (lemma0 x)
#print axioms result1
end Case1
end Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.closed (.var "A"))) (.univ "B" .S (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.join (.var "A") (.interior (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (closed A) (all B S (sub (int (join A B)) (join A (int B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support0.Case0.result0.2.2 s).2
  have secondLaw := (Support0.Case1.result1.2.2 s).2
  unfold Support0.Case0.conclusion at firstLaw
  unfold Support0.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h; exact firstLaw v h
  · intro h; exact secondLaw v trivial (h (fun z => ¬ v z) trivial)
#print axioms result0
end Case0
namespace Support1
namespace Case0
def conclusion : Formula := (.univ "A" .O (.univ "B" .S (.atom (.sub (.interior (.join (.var "B") (.var "A"))) (.join (.var "B") (.interior (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A O (all B S (sub (int (join B A)) (join B (int A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => ((v1 z) ∨ (v0 z)))
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (v0 → b0) → (b0 → v0) → (b1 → (v1 ∨ v0)) → (b1 → (v1 ∨ b0)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) ((openTest s _).mp d0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => ((v1 z) ∨ (v0 z))) x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.neg (.var "A")) (.var "A"))) (.join (.neg (.var "A")) (.interior (.var "A"))))) (.atom (.opened (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (join (neg A) A)) (join (neg A) (int A))) (open A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => ((¬ (v0 z)) ∨ (v0 z)))
  let b1 : X → Prop := I s (fun z => (v0 z))
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((¬ (v0 z)) ∨ (v0 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), (b0 → ((¬ v0) ∨ b1)) → (b0 → ((¬ v0) ∨ v0)) → (b1 → v0) → True → ((¬ v0) ∨ v0) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => ((¬ (v0 z)) ∨ (v0 z))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), (b0 → ((¬ v0) ∨ b1)) → (b0 → ((¬ v0) ∨ v0)) → (b1 → v0) → (True → b0) → (v0 → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => ((¬ (v0 z)) ∨ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result1
end Case1
end Support1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.opened (.var "A"))) (.univ "B" .S (.atom (.sub (.interior (.join (.var "B") (.var "A"))) (.join (.var "B") (.interior (.var "A"))))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (open A) (all B S (sub (int (join B A)) (join B (int A))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support1.Case0.result0.2.2 s).2
  have secondLaw := (Support1.Case1.result1.2.2 s).2
  unfold Support1.Case0.conclusion at firstLaw
  unfold Support1.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h; exact firstLaw v h
  · intro h; exact secondLaw v trivial (h (fun z => ¬ v z) trivial)
#print axioms result1
end Case1
namespace Support2
namespace Case0
def conclusion : Formula := (.univ "A" .O (.univ "B" .S (.atom (.sub (.join (.var "A") (.interior (.var "B"))) (.interior (.join (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A O (all B S (sub (join A (int B)) (int (join A B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (v0 z))
  let b1 : X → Prop := I s (fun z => (v1 z))
  let b2 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => ((v0 z) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → (b0 → v0) → (b1 → v1) → (b2 → (v0 ∨ v1)) → (True ∧ b0) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) ((openTest s _).mp d0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => ((v0 z) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (v1 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → (b0 → v0) → (b1 → v1) → (b2 → (v0 ∨ v1)) → (True ∧ b1) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) ((openTest s _).mp d0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b0) → (b0 → v0) → (b1 → v1) → (b2 → (v0 ∨ v1)) → ((True ∧ b0) → b2) → ((True ∧ b1) → b2) → ((v0 ∨ b1) → b2) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) ((openTest s _).mp d0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (lemma0 x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.var "A") (.interior (.var "A"))) (.interior (.join (.var "A") (.var "A"))))) (.atom (.opened (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join A (int A)) (int (join A A))) (open A)))" ∧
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
  let b1 : X → Prop := I s (fun z => ((v0 z) ∨ (v0 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), ((v0 ∨ b0) → b1) → (b0 → v0) → (b1 → (v0 ∨ v0)) → (True ∧ b1) → v0 := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((v0 ∨ b0) → b1) → (b0 → v0) → (b1 → (v0 ∨ v0)) → ((True ∧ b1) → b0) → (v0 → b0) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (lemma0 x)
#print axioms result1
end Case1
end Support2
namespace Case2
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.opened (.var "A"))) (.univ "B" .S (.atom (.sub (.join (.var "A") (.interior (.var "B"))) (.interior (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result2 : conclusion.text = "(all A S (iff (open A) (all B S (sub (join A (int B)) (int (join A B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support2.Case0.result0.2.2 s).2
  have secondLaw := (Support2.Case1.result1.2.2 s).2
  unfold Support2.Case0.conclusion at firstLaw
  unfold Support2.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h; exact firstLaw v h
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result2
end Case2
