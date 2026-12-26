import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.cl (.var "A")))))) (.atom (.sub (.interior (.cl (.meet (.var "A") (.var "B")))) (.neg (.meet (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (cl (neg (cl A)))) (sub (int (cl (meet A B))) (neg (meet A B))))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∧ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ b2)) → (True ∧ b0) → (¬ (v0 ∧ v1)) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma2 : ∀ x, (True ∧ (b3 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (¬ (¬ (b0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (b2 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ b2)) → ((True ∧ b0) → b2) → (True ∧ b3) → (¬ (¬ (¬ b0))) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ (¬ b0)))) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ b2)) → ((True ∧ b3) → b1) → (b3 → (¬ (v0 ∧ v1))) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b0 z))))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma2 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.cl (.meet (.var "A") (.var "A")))) (.neg (.meet (.var "A") (.var "A"))))) (.atom (.sub (.var "A") (.cl (.neg (.cl (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (cl (meet A A))) (neg (meet A A))) (sub A (cl (neg (cl A))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (¬ (¬ (b2 z)))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∧ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b1 → (¬ (v0 ∧ v0))) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → (b3 → (¬ (¬ (¬ b2)))) → (True ∧ b0) → (¬ v0) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b2 z))))) x) hx
  have lemma3 : ∀ x, (True ∧ (b3 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (¬ (b2 z)))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b1 → (¬ (v0 ∧ v0))) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → (b3 → (¬ (¬ (¬ b2)))) → ((True ∧ b0) → b2) → (True ∧ b3) → (¬ b0) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b2 z))))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b1 → (¬ (v0 ∧ v0))) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → (b3 → (¬ (¬ (¬ b2)))) → ((True ∧ b3) → b1) → (v0 → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (¬ (b2 z))))) x) (lemma3 x)
#print axioms result1
end Case1
end Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.cl (.neg (.cl (.var "A")))))) (.univ "B" .S (.atom (.sub (.interior (.cl (.meet (.var "A") (.var "B")))) (.neg (.meet (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (sub A (cl (neg (cl A)))) (all B S (sub (int (cl (meet A B))) (neg (meet A B))))))" ∧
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
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result0
end Case0
namespace Support1
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.cl (.interior (.cl (.var "A")))) (.var "A"))) (.atom (.sub (.interior (.cl (.join (.var "A") (.var "B")))) (.join (.var "A") (.interior (.cl (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub (cl (int (cl A))) A) (sub (int (cl (join A B))) (join A (int (cl B)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b3 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (v1 z))))
  let b4 : X → Prop := I s (fun z => (¬ (b3 z)))
  let b5 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b6 : X → Prop := I s (fun z => (¬ (b5 z)))
  have lemma3 : ∀ x, ((True ∧ (b0 x)) ∧ (b5 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b0 x)) ∧ (b5 x))) (A := fun z => (¬ ((v0 z) ∨ (v1 z)))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z))))) (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 : Prop), ((¬ b2) → v0) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ (v0 ∨ v1))) → (b4 → (¬ b3)) → (b5 → (¬ v1)) → (b6 → (¬ b5)) → ((True ∧ b0) ∧ b5) → (¬ (v0 ∨ v1)) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b5 z))) x) hx
  have lemma4 : ∀ x, ((True ∧ (b0 x)) ∧ (b4 x)) → b6 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b0 x)) ∧ (b4 x))) (A := fun z => (¬ (b5 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z))))) (interior s (fun z => (¬ (b3 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 : Prop), ((¬ b2) → v0) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ (v0 ∨ v1))) → (b4 → (¬ b3)) → (b5 → (¬ v1)) → (b6 → (¬ b5)) → (((True ∧ b0) ∧ b5) → b3) → ((True ∧ b0) ∧ b4) → (¬ b5) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma3 x) hx
  have lemma5 : ∀ x, ((True ∧ (b4 x)) ∧ (b5 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b4 x)) ∧ (b5 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (b3 z))))) (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 : Prop), ((¬ b2) → v0) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ (v0 ∨ v1))) → (b4 → (¬ b3)) → (b5 → (¬ v1)) → (b6 → (¬ b5)) → (((True ∧ b0) ∧ b4) → b6) → ((True ∧ b4) ∧ b5) → (¬ b0) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma4 x) hx
  have lemma7 : ∀ x, ((True ∧ (b2 x)) ∧ (b4 x)) → b6 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b2 x)) ∧ (b4 x))) (A := fun z => (¬ (b5 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (b1 z))))) (interior s (fun z => (¬ (b3 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 : Prop), ((¬ b2) → v0) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ (v0 ∨ v1))) → (b4 → (¬ b3)) → (b5 → (¬ v1)) → (b6 → (¬ b5)) → (((True ∧ b4) ∧ b5) → b1) → ((True ∧ b2) ∧ b4) → (¬ b5) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma5 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 : Prop), ((¬ b2) → v0) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ (v0 ∨ v1))) → (b4 → (¬ b3)) → (b5 → (¬ v1)) → (b6 → (¬ b5)) → (((True ∧ b2) ∧ b4) → b6) → (b4 → (v0 ∨ b6)) := by
    intro v0 v1 b0 b1 b2 b3 b4 b5 b6
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma7 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.cl (.join (.var "A") (.interior (.neg (.var "A")))))) (.join (.var "A") (.interior (.cl (.interior (.neg (.var "A")))))))) (.atom (.sub (.cl (.interior (.cl (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (cl (join A (int (neg A))))) (join A (int (cl (int (neg A)))))) (sub (cl (int (cl A))) A)))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (b0 z))))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b4 : X → Prop := I s (fun z => (¬ (b3 z)))
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∨ (b0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), (b2 → (v0 ∨ b4)) → (b0 → (¬ v0)) → (b1 → (¬ (v0 ∨ b0))) → (b2 → (¬ b1)) → (b3 → (¬ b0)) → (b4 → (¬ b3)) → (True ∧ b1) → (¬ v0) := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (b0 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b3 z))) x) hx
  have lemma2 : ∀ x, True → b2 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (b1 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), (b2 → (v0 ∨ b4)) → (b0 → (¬ v0)) → (b1 → (¬ (v0 ∨ b0))) → (b2 → (¬ b1)) → (b3 → (¬ b0)) → (b4 → (¬ b3)) → ((True ∧ b1) → b0) → True → (¬ b1) := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (b0 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (lemma1 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), (b2 → (v0 ∨ b4)) → (b0 → (¬ v0)) → (b1 → (¬ (v0 ∨ b0))) → (b2 → (¬ b1)) → (b3 → (¬ b0)) → (b4 → (¬ b3)) → (True → b2) → ((¬ b4) → v0) := by
    intro v0 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (b0 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (lemma2 x)
#print axioms result1
end Case1
end Support1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.cl (.interior (.cl (.var "A")))) (.var "A"))) (.univ "B" .S (.atom (.sub (.interior (.cl (.join (.var "A") (.var "B")))) (.join (.var "A") (.interior (.cl (.var "B")))))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (sub (cl (int (cl A))) A) (all B S (sub (int (cl (join A B))) (join A (int (cl B)))))))" ∧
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
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h (I s (fun z => ¬ v z)) trivial)
#print axioms result1
end Case1
namespace Support2
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.cl (.interior (.cl (.var "A")))))) (.atom (.sub (.meet (.var "A") (.interior (.cl (.var "B")))) (.cl (.meet (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (cl (int (cl A)))) (sub (meet A (int (cl B))) (cl (meet (cl A) B))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b4 : X → Prop := I s (fun z => (¬ (b3 z)))
  let b5 : X → Prop := I s (fun z => (¬ ((¬ (b0 z)) ∧ (v1 z))))
  have lemma4 : ∀ x, ((True ∧ (b1 x)) ∧ (b5 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b1 x)) ∧ (b5 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z))))) (interior s (fun z => (¬ ((¬ (b0 z)) ∧ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 : Prop), (v0 → (¬ b2)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ v1)) → (b4 → (¬ b3)) → (b5 → (¬ ((¬ b0) ∧ v1))) → ((True ∧ b1) ∧ b5) → (¬ v1) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ ((¬ (b0 z)) ∧ (v1 z)))) x) hx
  have lemma5 : ∀ x, ((True ∧ (b4 x)) ∧ (b5 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b4 x)) ∧ (b5 x))) (A := fun z => (¬ (b1 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (b3 z))))) (interior s (fun z => (¬ ((¬ (b0 z)) ∧ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 : Prop), (v0 → (¬ b2)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ v1)) → (b4 → (¬ b3)) → (b5 → (¬ ((¬ b0) ∧ v1))) → (((True ∧ b1) ∧ b5) → b3) → ((True ∧ b4) ∧ b5) → (¬ b1) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ ((¬ (b0 z)) ∧ (v1 z)))) x) (lemma4 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 : Prop), (v0 → (¬ b2)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ v1)) → (b4 → (¬ b3)) → (b5 → (¬ ((¬ b0) ∧ v1))) → (((True ∧ b4) ∧ b5) → b2) → ((v0 ∧ b4) → (¬ b5)) := by
    intro v0 v1 b0 b1 b2 b3 b4 b5
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ ((¬ (b0 z)) ∧ (v1 z)))) x) (lemma5 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.var "A") (.interior (.cl (.interior (.neg (.var "A")))))) (.cl (.meet (.cl (.var "A")) (.interior (.neg (.var "A"))))))) (.atom (.sub (.var "A") (.cl (.interior (.cl (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (meet A (int (cl (int (neg A))))) (cl (meet (cl A) (int (neg A))))) (sub A (cl (int (cl A))))))" ∧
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
  let b3 : X → Prop := I s (fun z => (¬ ((¬ (b0 z)) ∧ (b0 z))))
  have lemma0 : ∀ x, True → b3 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ ((¬ (b0 z)) ∧ (b0 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∧ b2) → (¬ b3)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ ((¬ b0) ∧ b0))) → True → (¬ ((¬ b0) ∧ b0)) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ ((¬ (b0 z)) ∧ (b0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∧ b2) → (¬ b3)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ ((¬ b0) ∧ b0))) → (True → b3) → (v0 → (¬ b2)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ ((¬ (b0 z)) ∧ (b0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
end Support2
namespace Case2
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.cl (.interior (.cl (.var "A")))))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.interior (.cl (.var "B")))) (.cl (.meet (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result2 : conclusion.text = "(all A S (iff (sub A (cl (int (cl A)))) (all B S (sub (meet A (int (cl B))) (cl (meet (cl A) B))))))" ∧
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
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h (I s (fun z => ¬ v z)) trivial)
#print axioms result2
end Case2
namespace Support3
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.neg (.var "A")) (.cl (.interior (.var "A"))))) (.atom (.sub (.neg (.meet (.var "A") (.var "B"))) (.cl (.interior (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub (neg A) (cl (int A))) (sub (neg (meet A B)) (cl (int (join A B)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => ((v0 z) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), ((¬ v0) → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ b2)) → (True ∧ b0) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), ((¬ v0) → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ b2)) → (True ∧ b1) → v0 := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma2 : ∀ x, (True ∧ (b3 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b2 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), ((¬ v0) → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ b2)) → ((True ∧ b0) → b2) → (True ∧ b3) → (¬ b0) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), ((¬ v0) → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ b2)) → ((True ∧ b1) → b0) → ((True ∧ b3) → b1) → ((¬ (v0 ∧ v1)) → (¬ b3)) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma1 x) (lemma2 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.neg (.meet (.var "A") (.var "A"))) (.cl (.interior (.join (.var "A") (.var "A")))))) (.atom (.sub (.neg (.var "A")) (.cl (.interior (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (neg (meet A A)) (cl (int (join A A)))) (sub (neg A) (cl (int A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => ((v0 z) ∨ (v0 z)))
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (v0 z))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ (v0 ∧ v0)) → (¬ b1)) → (b0 → (v0 ∨ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (True ∧ b0) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma3 : ∀ x, (True ∧ (b3 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b2 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ (v0 ∧ v0)) → (¬ b1)) → (b0 → (v0 ∨ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → ((True ∧ b0) → b2) → (True ∧ b3) → (¬ b0) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ (v0 ∧ v0)) → (¬ b1)) → (b0 → (v0 ∨ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → ((True ∧ b3) → b1) → ((¬ v0) → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma3 x)
#print axioms result1
end Case1
end Support3
namespace Case3
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.neg (.var "A")) (.cl (.interior (.var "A"))))) (.univ "B" .S (.atom (.sub (.neg (.meet (.var "A") (.var "B"))) (.cl (.interior (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
theorem result3 : conclusion.text = "(all A S (iff (sub (neg A) (cl (int A))) (all B S (sub (neg (meet A B)) (cl (int (join A B)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support3.Case0.result0.2.2 s).2
  have secondLaw := (Support3.Case1.result1.2.2 s).2
  unfold Support3.Case0.conclusion at firstLaw
  unfold Support3.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result3
end Case3
namespace Support4
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.same (.cl (.var "A")) (.cl (.neg (.var "A"))))) (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.cl (.var "A")) (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (same (cl A) (cl (neg A))) (sub (join (int A) B) (meet (cl A) B)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  let b2 : X → Prop := I s (fun z => (v0 z))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ b0) ↔ (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ v0))) → (b2 → v0) → (True ∧ b2) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), ((¬ b0) ↔ (¬ b1)) → (b0 → (¬ v0)) → (b1 → (¬ (¬ v0))) → (b2 → v0) → ((True ∧ b2) → b1) → ((b2 ∨ v1) → ((¬ b0) ∧ v1)) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.interior (.var "A")) (.neg (.var "A"))) (.meet (.cl (.var "A")) (.neg (.var "A"))))) (.atom (.same (.cl (.var "A")) (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join (int A) (neg A)) (meet (cl A) (neg A))) (same (cl A) (cl (neg A)))))" ∧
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
  have step : ∀ (v0 b0 b1 b2 : Prop), ((b0 ∨ (¬ v0)) → ((¬ b1) ∧ (¬ v0))) → (b0 → v0) → (b1 → (¬ v0)) → (b2 → (¬ (¬ v0))) → ((True ∧ b2) → b0) → ((¬ b1) ↔ (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
end Support4
namespace Case4
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.same (.cl (.var "A")) (.cl (.neg (.var "A"))))) (.univ "B" .S (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.cl (.var "A")) (.var "B")))))))
set_option maxHeartbeats 2400000 in
theorem result4 : conclusion.text = "(all A S (iff (same (cl A) (cl (neg A))) (all B S (sub (join (int A) B) (meet (cl A) B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support4.Case0.result0.2.2 s).2
  have secondLaw := (Support4.Case1.result1.2.2 s).2
  unfold Support4.Case0.conclusion at firstLaw
  unfold Support4.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h (fun z => ¬ v z) trivial)
#print axioms result4
end Case4
namespace Support5
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A"))) (.atom (.sub (.interior (.join (.interior (.var "A")) (.var "B"))) (.join (.var "A") (.cl (.interior (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub (int (cl (int A))) A) (sub (int (join (int A) B)) (join A (cl (int B)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b3 : X → Prop := I s (fun z => ((b0 z) ∨ (v1 z)))
  let b4 : X → Prop := I s (fun z => (v1 z))
  let b5 : X → Prop := I s (fun z => (¬ (b4 z)))
  have lemma3 : ∀ x, ((True ∧ (b1 x)) ∧ (b3 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b1 x)) ∧ (b3 x))) (A := fun z => (v1 z)) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z))))) (interior s (fun z => ((b0 z) ∨ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 : Prop), (b2 → v0) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (b0 ∨ v1)) → (b4 → v1) → (b5 → (¬ b4)) → ((True ∧ b1) ∧ b3) → v1 := by
      intro v0 v1 b0 b1 b2 b3 b4 b5
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => ((b0 z) ∨ (v1 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (b4 z))) x) hx
  have lemma5 : ∀ x, ((True ∧ (b3 x)) ∧ (b5 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b3 x)) ∧ (b5 x))) (A := fun z => (¬ (b1 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => ((b0 z) ∨ (v1 z))))) (interior s (fun z => (¬ (b4 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 : Prop), (b2 → v0) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (b0 ∨ v1)) → (b4 → v1) → (b5 → (¬ b4)) → (((True ∧ b1) ∧ b3) → b4) → ((True ∧ b3) ∧ b5) → (¬ b1) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => ((b0 z) ∨ (v1 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (b4 z))) x) (lemma3 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 : Prop), (b2 → v0) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (b0 ∨ v1)) → (b4 → v1) → (b5 → (¬ b4)) → (((True ∧ b3) ∧ b5) → b2) → (b3 → (v0 ∨ (¬ b5))) := by
    intro v0 v1 b0 b1 b2 b3 b4 b5
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => ((b0 z) ∨ (v1 z))) x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => (¬ (b4 z))) x) (lemma5 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.join (.interior (.var "A")) (.cl (.neg (.var "A"))))) (.join (.var "A") (.cl (.interior (.cl (.neg (.var "A")))))))) (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (join (int A) (cl (neg A)))) (join A (cl (int (cl (neg A)))))) (sub (int (cl (int A))) A)))" ∧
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
  let b2 : X → Prop := I s (fun z => ((b0 z) ∨ (¬ (b1 z))))
  let b3 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b4 : X → Prop := I s (fun z => (¬ (b3 z)))
  let b5 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b6 : X → Prop := I s (fun z => (¬ (b5 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 : Prop), (b2 → (v0 ∨ (¬ b4))) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (b0 ∨ (¬ b1))) → (b3 → (¬ b1)) → (b4 → (¬ b3)) → (b5 → (¬ b0)) → (b6 → (¬ b5)) → (True ∧ b0) → (¬ (¬ v0)) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => ((b0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b5 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 : Prop), (b2 → (v0 ∨ (¬ b4))) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (b0 ∨ (¬ b1))) → (b3 → (¬ b1)) → (b4 → (¬ b3)) → (b5 → (¬ b0)) → (b6 → (¬ b5)) → (True ∧ b1) → v0 := by
      intro v0 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => ((b0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b5 z))) x) hx
  have lemma8 : ∀ x, True → b2 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => ((b0 z) ∨ (¬ (b1 z)))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 : Prop), (b2 → (v0 ∨ (¬ b4))) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (b0 ∨ (¬ b1))) → (b3 → (¬ b1)) → (b4 → (¬ b3)) → (b5 → (¬ b0)) → (b6 → (¬ b5)) → ((True ∧ b1) → b0) → True → (b0 ∨ (¬ b1)) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => ((b0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma1 x) hx
  have lemma9 : ∀ x, (True ∧ (b3 x)) → b5 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b1 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 : Prop), (b2 → (v0 ∨ (¬ b4))) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (b0 ∨ (¬ b1))) → (b3 → (¬ b1)) → (b4 → (¬ b3)) → (b5 → (¬ b0)) → (b6 → (¬ b5)) → ((True ∧ b0) → b1) → (True ∧ b3) → (¬ b0) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => ((b0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma0 x) hx
  have lemma10 : ∀ x, (True ∧ (b6 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b6 x))) (A := fun z => (¬ (b3 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b5 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 : Prop), (b2 → (v0 ∨ (¬ b4))) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (b0 ∨ (¬ b1))) → (b3 → (¬ b1)) → (b4 → (¬ b3)) → (b5 → (¬ b0)) → (b6 → (¬ b5)) → ((True ∧ b3) → b5) → (True ∧ b6) → (¬ b3) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => ((b0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma9 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 : Prop), (b2 → (v0 ∨ (¬ b4))) → (b0 → v0) → (b1 → (¬ (¬ v0))) → (b2 → (b0 ∨ (¬ b1))) → (b3 → (¬ b1)) → (b4 → (¬ b3)) → (b5 → (¬ b0)) → (b6 → (¬ b5)) → (True → b2) → ((True ∧ b6) → b4) → (b6 → v0) := by
    intro v0 b0 b1 b2 b3 b4 b5 b6
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => ((b0 z) ∨ (¬ (b1 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma8 x) (lemma10 x)
#print axioms result1
end Case1
end Support5
namespace Case5
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A"))) (.univ "B" .S (.atom (.sub (.interior (.join (.interior (.var "A")) (.var "B"))) (.join (.var "A") (.cl (.interior (.var "B")))))))))
set_option maxHeartbeats 2400000 in
theorem result5 : conclusion.text = "(all A S (iff (sub (int (cl (int A))) A) (all B S (sub (int (join (int A) B)) (join A (cl (int B)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support5.Case0.result0.2.2 s).2
  have secondLaw := (Support5.Case1.result1.2.2 s).2
  unfold Support5.Case0.conclusion at firstLaw
  unfold Support5.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h (K s (fun z => ¬ v z)) trivial)
#print axioms result5
end Case5
namespace Support6
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.interior (.cl (.interior (.var "A")))))) (.atom (.sub (.meet (.var "A") (.interior (.cl (.var "B")))) (.interior (.cl (.meet (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (int (cl (int A)))) (sub (meet A (int (cl B))) (int (cl (meet A B)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b4 : X → Prop := I s (fun z => (¬ (b3 z)))
  let b5 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  let b6 : X → Prop := I s (fun z => (¬ (b5 z)))
  have lemma2 : ∀ x, ((True ∧ (b0 x)) ∧ (b5 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b0 x)) ∧ (b5 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (v0 z)))) (interior s (fun z => (¬ ((v0 z) ∧ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 : Prop), (v0 → b2) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ v1)) → (b4 → (¬ b3)) → (b5 → (¬ (v0 ∧ v1))) → (b6 → (¬ b5)) → ((True ∧ b0) ∧ b5) → (¬ v1) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b5 z))) x) hx
  have lemma3 : ∀ x, ((True ∧ (b0 x)) ∧ (b4 x)) → b6 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b0 x)) ∧ (b4 x))) (A := fun z => (¬ (b5 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (v0 z)))) (interior s (fun z => (¬ (b3 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 : Prop), (v0 → b2) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ v1)) → (b4 → (¬ b3)) → (b5 → (¬ (v0 ∧ v1))) → (b6 → (¬ b5)) → (((True ∧ b0) ∧ b5) → b3) → ((True ∧ b0) ∧ b4) → (¬ b5) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma2 x) hx
  have lemma4 : ∀ x, ((True ∧ (b4 x)) ∧ (b5 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b4 x)) ∧ (b5 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (b3 z))))) (interior s (fun z => (¬ ((v0 z) ∧ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 : Prop), (v0 → b2) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ v1)) → (b4 → (¬ b3)) → (b5 → (¬ (v0 ∧ v1))) → (b6 → (¬ b5)) → (((True ∧ b0) ∧ b4) → b6) → ((True ∧ b4) ∧ b5) → (¬ b0) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma3 x) hx
  have lemma7 : ∀ x, ((True ∧ (b2 x)) ∧ (b4 x)) → b6 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b2 x)) ∧ (b4 x))) (A := fun z => (¬ (b5 z))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (b1 z))))) (interior s (fun z => (¬ (b3 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 : Prop), (v0 → b2) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ v1)) → (b4 → (¬ b3)) → (b5 → (¬ (v0 ∧ v1))) → (b6 → (¬ b5)) → (((True ∧ b4) ∧ b5) → b1) → ((True ∧ b2) ∧ b4) → (¬ b5) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma4 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 : Prop), (v0 → b2) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ b1)) → (b3 → (¬ v1)) → (b4 → (¬ b3)) → (b5 → (¬ (v0 ∧ v1))) → (b6 → (¬ b5)) → (((True ∧ b2) ∧ b4) → b6) → ((v0 ∧ b4) → b6) := by
    intro v0 v1 b0 b1 b2 b3 b4 b5 b6
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b5 z))) x) (lemma7 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.conj (.atom (.sub (.meet (.var "A") (.interior (.cl (.neg (.var "A"))))) (.interior (.cl (.meet (.var "A") (.neg (.var "A"))))))) (.atom (.sub (.meet (.var "A") (.interior (.cl (.join (.var "A") (.neg (.var "A")))))) (.interior (.cl (.meet (.var "A") (.join (.var "A") (.neg (.var "A"))))))))) (.atom (.sub (.var "A") (.interior (.cl (.interior (.var "A"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (and (sub (meet A (int (cl (neg A)))) (int (cl (meet A (neg A))))) (sub (meet A (int (cl (join A (neg A))))) (int (cl (meet A (join A (neg A))))))) (sub A (int (cl (int A))))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z)))))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  let b4 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (¬ (v0 z)))))
  let b5 : X → Prop := I s (fun z => (¬ (b4 z)))
  let b6 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ ((v0 z) ∨ (¬ (v0 z))))))
  let b7 : X → Prop := I s (fun z => (¬ (b6 z)))
  let b8 : X → Prop := I s (fun z => (v0 z))
  let b9 : X → Prop := I s (fun z => (¬ (b8 z)))
  let b10 : X → Prop := I s (fun z => (¬ (b9 z)))
  have lemma0 : ∀ x, True → b2 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Prop), ((v0 ∧ b1) → b3) → ((v0 ∧ b5) → b7) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ (¬ v0)))) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∨ (¬ v0)))) → (b5 → (¬ b4)) → (b6 → (¬ (v0 ∧ (v0 ∨ (¬ v0))))) → (b7 → (¬ b6)) → (b8 → v0) → (b9 → (¬ b8)) → (b10 → (¬ b9)) → True → (¬ (v0 ∧ (¬ v0))) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (b8 x) (b9 x) (b10 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ ((v0 z) ∨ (¬ (v0 z)))))) x) (iSub s (fun z => (¬ (b6 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b8 z))) x) (iSub s (fun z => (¬ (b9 z))) x) hx
  have lemma1 : ∀ x, True → b5 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ (b4 z))) s.total
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Prop), ((v0 ∧ b1) → b3) → ((v0 ∧ b5) → b7) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ (¬ v0)))) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∨ (¬ v0)))) → (b5 → (¬ b4)) → (b6 → (¬ (v0 ∧ (v0 ∨ (¬ v0))))) → (b7 → (¬ b6)) → (b8 → v0) → (b9 → (¬ b8)) → (b10 → (¬ b9)) → True → (¬ b4) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (b8 x) (b9 x) (b10 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ ((v0 z) ∨ (¬ (v0 z)))))) x) (iSub s (fun z => (¬ (b6 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b8 z))) x) (iSub s (fun z => (¬ (b9 z))) x) hx
  have lemma2 : ∀ x, ((True ∧ (b1 x)) ∧ (b2 x)) → b6 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b1 x)) ∧ (b2 x))) (A := fun z => (¬ ((v0 z) ∧ ((v0 z) ∨ (¬ (v0 z)))))) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z))))) (interior s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z)))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Prop), ((v0 ∧ b1) → b3) → ((v0 ∧ b5) → b7) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ (¬ v0)))) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∨ (¬ v0)))) → (b5 → (¬ b4)) → (b6 → (¬ (v0 ∧ (v0 ∨ (¬ v0))))) → (b7 → (¬ b6)) → (b8 → v0) → (b9 → (¬ b8)) → (b10 → (¬ b9)) → ((True ∧ b1) ∧ b2) → (¬ (v0 ∧ (v0 ∨ (¬ v0)))) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (b8 x) (b9 x) (b10 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ ((v0 z) ∨ (¬ (v0 z)))))) x) (iSub s (fun z => (¬ (b6 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b8 z))) x) (iSub s (fun z => (¬ (b9 z))) x) hx
  have lemma5 : ∀ x, (True ∧ (b0 x)) → b8 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Prop), ((v0 ∧ b1) → b3) → ((v0 ∧ b5) → b7) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ (¬ v0)))) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∨ (¬ v0)))) → (b5 → (¬ b4)) → (b6 → (¬ (v0 ∧ (v0 ∨ (¬ v0))))) → (b7 → (¬ b6)) → (b8 → v0) → (b9 → (¬ b8)) → (b10 → (¬ b9)) → (True ∧ b0) → v0 := by
      intro v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (b8 x) (b9 x) (b10 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ ((v0 z) ∨ (¬ (v0 z)))))) x) (iSub s (fun z => (¬ (b6 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b8 z))) x) (iSub s (fun z => (¬ (b9 z))) x) hx
  have lemma8 : ∀ x, (True ∧ (b9 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b9 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b8 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Prop), ((v0 ∧ b1) → b3) → ((v0 ∧ b5) → b7) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ (¬ v0)))) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∨ (¬ v0)))) → (b5 → (¬ b4)) → (b6 → (¬ (v0 ∧ (v0 ∨ (¬ v0))))) → (b7 → (¬ b6)) → (b8 → v0) → (b9 → (¬ b8)) → (b10 → (¬ b9)) → ((True ∧ b0) → b8) → (True ∧ b9) → (¬ b0) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (b8 x) (b9 x) (b10 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ ((v0 z) ∨ (¬ (v0 z)))))) x) (iSub s (fun z => (¬ (b6 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b8 z))) x) (iSub s (fun z => (¬ (b9 z))) x) (lemma5 x) hx
  have lemma10 : ∀ x, (True ∧ (b7 x)) → b10 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b7 x))) (A := fun z => (¬ (b9 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b6 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Prop), ((v0 ∧ b1) → b3) → ((v0 ∧ b5) → b7) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ (¬ v0)))) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∨ (¬ v0)))) → (b5 → (¬ b4)) → (b6 → (¬ (v0 ∧ (v0 ∨ (¬ v0))))) → (b7 → (¬ b6)) → (b8 → v0) → (b9 → (¬ b8)) → (b10 → (¬ b9)) → (True → b2) → (((True ∧ b1) ∧ b2) → b6) → ((True ∧ b9) → b1) → (True ∧ b7) → (¬ b9) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (b8 x) (b9 x) (b10 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ ((v0 z) ∨ (¬ (v0 z)))))) x) (iSub s (fun z => (¬ (b6 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b8 z))) x) (iSub s (fun z => (¬ (b9 z))) x) (lemma0 x) (lemma2 x) (lemma8 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Prop), ((v0 ∧ b1) → b3) → ((v0 ∧ b5) → b7) → (b0 → (¬ (¬ v0))) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ (¬ v0)))) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∨ (¬ v0)))) → (b5 → (¬ b4)) → (b6 → (¬ (v0 ∧ (v0 ∨ (¬ v0))))) → (b7 → (¬ b6)) → (b8 → v0) → (b9 → (¬ b8)) → (b10 → (¬ b9)) → (True → b5) → ((True ∧ b7) → b10) → (v0 → b10) := by
    intro v0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (b8 x) (b9 x) (b10 x) (h0.1 x) (h0.2 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ ((v0 z) ∨ (¬ (v0 z)))))) x) (iSub s (fun z => (¬ (b6 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b8 z))) x) (iSub s (fun z => (¬ (b9 z))) x) (lemma1 x) (lemma10 x)
#print axioms result1
end Case1
end Support6
namespace Case6
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.interior (.cl (.interior (.var "A")))))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.interior (.cl (.var "B")))) (.interior (.cl (.meet (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
theorem result6 : conclusion.text = "(all A S (iff (sub A (int (cl (int A)))) (all B S (sub (meet A (int (cl B))) (int (cl (meet A B)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support6.Case0.result0.2.2 s).2
  have secondLaw := (Support6.Case1.result1.2.2 s).2
  unfold Support6.Case0.conclusion at firstLaw
  unfold Support6.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial ⟨(h (fun z => ¬ v z) trivial), (h (fun z => v z ∨ (fun z => ¬ v z) z) trivial)⟩
#print axioms result6
end Case6
namespace Support7
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.interior (.cl (.var "A"))) (.cl (.interior (.var "A"))))) (.atom (.sub (.interior (.cl (.meet (.var "A") (.var "B")))) (.cl (.interior (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub (int (cl A)) (cl (int A))) (sub (int (cl (meet A B))) (cl (int (join A B)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (v0 z))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  let b4 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  let b5 : X → Prop := I s (fun z => (¬ (b4 z)))
  let b6 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  let b7 : X → Prop := I s (fun z => (¬ (b6 z)))
  have lemma2 : ∀ x, (True ∧ (b2 x)) → b6 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => ((v0 z) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 b7 : Prop), (b1 → (¬ b3)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∧ v1))) → (b5 → (¬ b4)) → (b6 → (v0 ∨ v1)) → (b7 → (¬ b6)) → (True ∧ b2) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6 b7
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b6 z))) x) hx
  have lemma3 : ∀ x, (True ∧ (b0 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∧ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 b7 : Prop), (b1 → (¬ b3)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∧ v1))) → (b5 → (¬ b4)) → (b6 → (v0 ∨ v1)) → (b7 → (¬ b6)) → (True ∧ b0) → (¬ (v0 ∧ v1)) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6 b7
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b6 z))) x) hx
  have lemma4 : ∀ x, (True ∧ (b5 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b5 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b4 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 b7 : Prop), (b1 → (¬ b3)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∧ v1))) → (b5 → (¬ b4)) → (b6 → (v0 ∨ v1)) → (b7 → (¬ b6)) → ((True ∧ b0) → b4) → (True ∧ b5) → (¬ b0) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6 b7
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b6 z))) x) (lemma3 x) hx
  have lemma5 : ∀ x, (True ∧ (b7 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b7 x))) (A := fun z => (¬ (b2 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b6 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 b7 : Prop), (b1 → (¬ b3)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∧ v1))) → (b5 → (¬ b4)) → (b6 → (v0 ∨ v1)) → (b7 → (¬ b6)) → ((True ∧ b2) → b6) → (True ∧ b7) → (¬ b2) := by
      intro v0 v1 b0 b1 b2 b3 b4 b5 b6 b7
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b6 z))) x) (lemma2 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 b5 b6 b7 : Prop), (b1 → (¬ b3)) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (b4 → (¬ (v0 ∧ v1))) → (b5 → (¬ b4)) → (b6 → (v0 ∨ v1)) → (b7 → (¬ b6)) → ((True ∧ b5) → b1) → ((True ∧ b7) → b3) → (b5 → (¬ b7)) := by
    intro v0 v1 b0 b1 b2 b3 b4 b5 b6 b7
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b6 z))) x) (lemma4 x) (lemma5 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.cl (.meet (.var "A") (.var "A")))) (.cl (.interior (.join (.var "A") (.var "A")))))) (.atom (.sub (.interior (.cl (.var "A"))) (.cl (.interior (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (cl (meet A A))) (cl (int (join A A)))) (sub (int (cl A)) (cl (int A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => ((v0 z) ∨ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  let b4 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b5 : X → Prop := I s (fun z => (¬ (b4 z)))
  let b6 : X → Prop := I s (fun z => (v0 z))
  let b7 : X → Prop := I s (fun z => (¬ (b6 z)))
  have lemma3 : ∀ x, (True ∧ (b0 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∧ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 : Prop), (b1 → (¬ b3)) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v0)) → (b3 → (¬ b2)) → (b4 → (¬ v0)) → (b5 → (¬ b4)) → (b6 → v0) → (b7 → (¬ b6)) → (True ∧ b0) → (¬ v0) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6 b7
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b6 z))) x) hx
  have lemma6 : ∀ x, (True ∧ (b2 x)) → b6 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 : Prop), (b1 → (¬ b3)) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v0)) → (b3 → (¬ b2)) → (b4 → (¬ v0)) → (b5 → (¬ b4)) → (b6 → v0) → (b7 → (¬ b6)) → (True ∧ b2) → v0 := by
      intro v0 b0 b1 b2 b3 b4 b5 b6 b7
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b6 z))) x) hx
  have lemma11 : ∀ x, (True ∧ (b5 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b5 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b4 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 : Prop), (b1 → (¬ b3)) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v0)) → (b3 → (¬ b2)) → (b4 → (¬ v0)) → (b5 → (¬ b4)) → (b6 → v0) → (b7 → (¬ b6)) → ((True ∧ b0) → b4) → (True ∧ b5) → (¬ b0) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6 b7
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b6 z))) x) (lemma3 x) hx
  have lemma12 : ∀ x, (True ∧ (b7 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b7 x))) (A := fun z => (¬ (b2 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b6 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 : Prop), (b1 → (¬ b3)) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v0)) → (b3 → (¬ b2)) → (b4 → (¬ v0)) → (b5 → (¬ b4)) → (b6 → v0) → (b7 → (¬ b6)) → ((True ∧ b2) → b6) → (True ∧ b7) → (¬ b2) := by
      intro v0 b0 b1 b2 b3 b4 b5 b6 b7
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b6 z))) x) (lemma6 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 b4 b5 b6 b7 : Prop), (b1 → (¬ b3)) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v0)) → (b3 → (¬ b2)) → (b4 → (¬ v0)) → (b5 → (¬ b4)) → (b6 → v0) → (b7 → (¬ b6)) → ((True ∧ b5) → b1) → ((True ∧ b7) → b3) → (b5 → (¬ b7)) := by
    intro v0 b0 b1 b2 b3 b4 b5 b6 b7
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) (b6 x) (b7 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b4 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b6 z))) x) (lemma11 x) (lemma12 x)
#print axioms result1
end Case1
end Support7
namespace Case7
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.interior (.cl (.var "A"))) (.cl (.interior (.var "A"))))) (.univ "B" .S (.atom (.sub (.interior (.cl (.meet (.var "A") (.var "B")))) (.cl (.interior (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
theorem result7 : conclusion.text = "(all A S (iff (sub (int (cl A)) (cl (int A))) (all B S (sub (int (cl (meet A B))) (cl (int (join A B)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support7.Case0.result0.2.2 s).2
  have secondLaw := (Support7.Case1.result1.2.2 s).2
  unfold Support7.Case0.conclusion at firstLaw
  unfold Support7.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result7
end Case7
namespace Support8
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.opened (.var "A"))) (.atom (.sub (.meet (.var "A") (.var "B")) (.interior (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (open A) (sub (meet A B) (int (join A B))))))" ∧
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
  let b1 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => ((v0 z) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (v0 → b0) → (b0 → v0) → (b1 → (v0 ∨ v1)) → (True ∧ b0) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (v0 → b0) → (b0 → v0) → (b1 → (v0 ∨ v1)) → ((True ∧ b0) → b1) → ((v0 ∧ v1) → b1) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.var "A") (.var "A")) (.interior (.join (.var "A") (.var "A"))))) (.atom (.opened (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (meet A A) (int (join A A))) (open A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => ((v0 z) ∨ (v0 z)))
  let b1 : X → Prop := I s (fun z => (v0 z))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), ((v0 ∧ v0) → b0) → (b0 → (v0 ∨ v0)) → (b1 → v0) → (True ∧ b0) → v0 := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((v0 ∧ v0) → b0) → (b0 → (v0 ∨ v0)) → (b1 → v0) → ((True ∧ b0) → b1) → (v0 → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result1
end Case1
end Support8
namespace Case8
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.opened (.var "A"))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.interior (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result8 : conclusion.text = "(all A S (iff (open A) (all B S (sub (meet A B) (int (join A B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support8.Case0.result0.2.2 s).2
  have secondLaw := (Support8.Case1.result1.2.2 s).2
  unfold Support8.Case0.conclusion at firstLaw
  unfold Support8.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result8
end Case8
namespace Support9
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.closed (.var "A"))) (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.join (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (closed A) (sub (cl (meet A B)) (join A B)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∧ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), ((¬ v0) → b0) → (b0 → (¬ v0)) → (b1 → (¬ (v0 ∧ v1))) → (True ∧ b0) → (¬ (v0 ∧ v1)) := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), ((¬ v0) → b0) → (b0 → (¬ v0)) → (b1 → (¬ (v0 ∧ v1))) → ((True ∧ b0) → b1) → ((¬ b1) → (v0 ∨ v1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.meet (.var "A") (.var "A"))) (.join (.var "A") (.var "A")))) (.atom (.closed (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (cl (meet A A)) (join A A)) (closed A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∧ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → (v0 ∨ v0)) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ v0)) → (True ∧ b0) → (¬ v0) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((¬ b0) → (v0 ∨ v0)) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ v0)) → ((True ∧ b0) → b1) → ((¬ v0) → b1) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (lemma0 x)
#print axioms result1
end Case1
end Support9
namespace Case9
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.closed (.var "A"))) (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.join (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
theorem result9 : conclusion.text = "(all A S (iff (closed A) (all B S (sub (cl (meet A B)) (join A B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support9.Case0.result0.2.2 s).2
  have secondLaw := (Support9.Case1.result1.2.2 s).2
  unfold Support9.Case0.conclusion at firstLaw
  unfold Support9.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result9
end Case9
namespace Support10
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.opened (.cl (.var "A")))) (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (open (cl A)) (sub (cl (meet A B)) (int (join (cl A) B))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  let b3 : X → Prop := I s (fun z => ((¬ (b0 z)) ∨ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∧ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ v1))) → (b3 → ((¬ b0) ∨ v1)) → (True ∧ b0) → (¬ (v0 ∧ v1)) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (v1 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => ((¬ (b0 z)) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ v1))) → (b3 → ((¬ b0) ∨ v1)) → (True ∧ b1) → ((¬ b0) ∨ v1) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ v1))) → (b3 → ((¬ b0) ∨ v1)) → ((True ∧ b0) → b2) → ((True ∧ b1) → b3) → ((¬ b2) → b3) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (v1 z))) x) (lemma0 x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.meet (.var "A") (.var "A"))) (.interior (.join (.cl (.var "A")) (.var "A"))))) (.atom (.opened (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (cl (meet A A)) (int (join (cl A) A))) (open (cl A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b2 : X → Prop := I s (fun z => ((¬ (b1 z)) ∨ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (b1 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∧ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b0) → b2) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ v0)) → (b2 → ((¬ b1) ∨ v0)) → (b3 → (¬ b1)) → (True ∧ b0) → (¬ v0) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b1 z)) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (b1 z))) (s.inter _ _ s.total (interior s (fun z => ((¬ (b1 z)) ∨ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b0) → b2) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ v0)) → (b2 → ((¬ b1) ∨ v0)) → (b3 → (¬ b1)) → (True ∧ b2) → (¬ b1) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b1 z)) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b0) → b2) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ v0)) → (b2 → ((¬ b1) ∨ v0)) → (b3 → (¬ b1)) → ((True ∧ b0) → b1) → ((True ∧ b2) → b3) → ((¬ b1) → b3) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b1 z)) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (lemma0 x) (lemma1 x)
#print axioms result1
end Case1
end Support10
namespace Case10
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.opened (.cl (.var "A")))) (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result10 : conclusion.text = "(all A S (iff (open (cl A)) (all B S (sub (cl (meet A B)) (int (join (cl A) B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support10.Case0.result0.2.2 s).2
  have secondLaw := (Support10.Case1.result1.2.2 s).2
  unfold Support10.Case0.conclusion at firstLaw
  unfold Support10.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result10
end Case10
namespace Support11
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.neg (.var "A")))) (.atom (.sub (.meet (.var "A") (.var "B")) (.neg (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (neg A)) (sub (meet A B) (neg (join A B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  intro x
  have step : ∀ (v0 v1 : Prop), (v0 → (¬ v0)) → ((v0 ∧ v1) → (¬ (v0 ∨ v1))) := by
    intro v0 v1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.var "A") (.var "A")) (.neg (.join (.var "A") (.var "A"))))) (.atom (.sub (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (meet A A) (neg (join A A))) (sub A (neg A))))" ∧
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
  have step : ∀ (v0 : Prop), ((v0 ∧ v0) → (¬ (v0 ∨ v0))) → (v0 → (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result1
end Case1
end Support11
namespace Case11
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.neg (.var "A")))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.neg (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result11 : conclusion.text = "(all A S (iff (sub A (neg A)) (all B S (sub (meet A B) (neg (join A B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Support11.Case0.result0.2.2 s).2
  have secondLaw := (Support11.Case1.result1.2.2 s).2
  unfold Support11.Case0.conclusion at firstLaw
  unfold Support11.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  constructor
  · intro h w hw; exact firstLaw v trivial w hw h
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result11
end Case11
