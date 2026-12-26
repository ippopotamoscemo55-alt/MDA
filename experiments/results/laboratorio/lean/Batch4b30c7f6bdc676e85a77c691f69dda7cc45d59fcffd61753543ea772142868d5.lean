import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Bridge0
namespace Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.opened (.cl (.var "A")))) (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.cl (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (open (cl A)) (sub (cl (meet A B)) (int (cl (join A B)))))))" ∧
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
  let b3 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (v1 z))))
  let b4 : X → Prop := I s (fun z => (¬ (b3 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∧ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ (v0 ∨ v1))) → (b4 → (¬ b3)) → (True ∧ b0) → (¬ (v0 ∧ v1)) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b3 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∨ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ (v0 ∨ v1))) → (b4 → (¬ b3)) → (True ∧ b3) → (¬ v0) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b3 z))) x) hx
  have lemma2 : ∀ x, (True ∧ (b1 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (b3 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ (v0 ∨ v1))) → (b4 → (¬ b3)) → ((True ∧ b3) → b0) → (True ∧ b1) → (¬ b3) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b3 z))) x) (lemma1 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∧ v1))) → (b3 → (¬ (v0 ∨ v1))) → (b4 → (¬ b3)) → ((True ∧ b0) → b2) → ((True ∧ b1) → b4) → ((¬ b2) → b4) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b3 z))) x) (lemma0 x) (lemma2 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.meet (.var "A") (.var "A"))) (.interior (.cl (.join (.var "A") (.var "A")))))) (.atom (.opened (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (cl (meet A A)) (int (cl (join A A)))) (open (cl A))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (v0 z))))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b4 : X → Prop := I s (fun z => (¬ (b3 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∨ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∧ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b2) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ (v0 ∨ v0))) → (b2 → (¬ b1)) → (b3 → (¬ v0)) → (b4 → (¬ b3)) → (True ∧ b0) → (¬ (v0 ∨ v0)) := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v0 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b3 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∨ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b2) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ (v0 ∨ v0))) → (b2 → (¬ b1)) → (b3 → (¬ v0)) → (b4 → (¬ b3)) → (True ∧ b1) → (¬ v0) := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v0 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b3 z))) x) hx
  have lemma2 : ∀ x, (True ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ ((v0 z) ∧ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b2) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ (v0 ∨ v0))) → (b2 → (¬ b1)) → (b3 → (¬ v0)) → (b4 → (¬ b3)) → (True ∧ b3) → (¬ (v0 ∧ v0)) := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v0 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b3 z))) x) hx
  have lemma3 : ∀ x, (True ∧ (b2 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (b3 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b1 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b2) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ (v0 ∨ v0))) → (b2 → (¬ b1)) → (b3 → (¬ v0)) → (b4 → (¬ b3)) → ((True ∧ b0) → b1) → ((True ∧ b3) → b0) → (True ∧ b2) → (¬ b3) := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v0 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (lemma0 x) (lemma2 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b2) → (b0 → (¬ (v0 ∧ v0))) → (b1 → (¬ (v0 ∨ v0))) → (b2 → (¬ b1)) → (b3 → (¬ v0)) → (b4 → (¬ b3)) → ((True ∧ b0) → b1) → ((True ∧ b1) → b3) → ((True ∧ b2) → b4) → ((¬ b3) → b4) := by
    intro v0 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v0 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v0 z)))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (lemma0 x) (lemma1 x) (lemma3 x)
#print axioms result1
end Case1
end Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.opened (.cl (.var "A")))) (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.cl (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (open (cl A)) (all B S (sub (cl (meet A B)) (int (cl (join A B)))))))" ∧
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
end Support1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.opened (.cl (.var "A")))) (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (open (cl A)) (all B S (sub (cl (meet A B)) (int (join (cl A) B))))))" ∧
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
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result1
end Case1
end Bridge0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.cl (.join (.var "A") (.var "B"))))))) (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.var "B"))) (.interior (.join (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (all B S (sub (cl (meet A B)) (int (cl (join A B))))) (all B S (sub (cl (meet A B)) (int (join (cl A) B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Bridge0.Case0.result0.2.2 s).2
  have secondLaw := (Bridge0.Case1.result1.2.2 s).2
  unfold Bridge0.Case0.conclusion at firstLaw
  unfold Bridge0.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  exact (firstLaw v trivial).symm.trans (secondLaw v trivial)
#print axioms result0
end Case0
namespace Bridge1
namespace Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.neg (.var "A")))) (.atom (.sub (.meet (.var "A") (.var "B")) (.neg (.meet (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (neg A)) (sub (meet A B) (neg (meet A B))))))" ∧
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
  have step : ∀ (v0 v1 : Prop), (v0 → (¬ v0)) → ((v0 ∧ v1) → (¬ (v0 ∧ v1))) := by
    intro v0 v1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.var "A") (.var "A")) (.neg (.meet (.var "A") (.var "A"))))) (.atom (.sub (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (meet A A) (neg (meet A A))) (sub A (neg A))))" ∧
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
  have step : ∀ (v0 : Prop), ((v0 ∧ v0) → (¬ (v0 ∧ v0))) → (v0 → (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result1
end Case1
end Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.neg (.var "A")))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.neg (.meet (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (sub A (neg A)) (all B S (sub (meet A B) (neg (meet A B))))))" ∧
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
end Support1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.neg (.var "A")))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.neg (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (sub A (neg A)) (all B S (sub (meet A B) (neg (join A B))))))" ∧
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
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result1
end Case1
end Bridge1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.neg (.meet (.var "A") (.var "B")))))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.neg (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (all B S (sub (meet A B) (neg (meet A B)))) (all B S (sub (meet A B) (neg (join A B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Bridge1.Case0.result0.2.2 s).2
  have secondLaw := (Bridge1.Case1.result1.2.2 s).2
  unfold Bridge1.Case0.conclusion at firstLaw
  unfold Bridge1.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  exact (firstLaw v trivial).symm.trans (secondLaw v trivial)
#print axioms result1
end Case1
namespace Bridge2
namespace Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.neg (.var "A")) (.var "A"))) (.atom (.sub (.neg (.meet (.var "A") (.var "B"))) (.join (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub (neg A) A) (sub (neg (meet A B)) (join A B)))))" ∧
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
  have step : ∀ (v0 v1 : Prop), ((¬ v0) → v0) → ((¬ (v0 ∧ v1)) → (v0 ∨ v1)) := by
    intro v0 v1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.neg (.meet (.var "A") (.var "A"))) (.join (.var "A") (.var "A")))) (.atom (.sub (.neg (.var "A")) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (neg (meet A A)) (join A A)) (sub (neg A) A)))" ∧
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
  have step : ∀ (v0 : Prop), ((¬ (v0 ∧ v0)) → (v0 ∨ v0)) → ((¬ v0) → v0) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result1
end Case1
end Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.neg (.var "A")) (.var "A"))) (.univ "B" .S (.atom (.sub (.neg (.meet (.var "A") (.var "B"))) (.join (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (sub (neg A) A) (all B S (sub (neg (meet A B)) (join A B)))))" ∧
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
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.neg (.var "A")) (.var "A"))) (.atom (.sub (.neg (.join (.var "A") (.var "B"))) (.meet (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub (neg A) A) (sub (neg (join A B)) (meet A B)))))" ∧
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
  have step : ∀ (v0 v1 : Prop), ((¬ v0) → v0) → ((¬ (v0 ∨ v1)) → (v0 ∧ v1)) := by
    intro v0 v1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.neg (.join (.var "A") (.var "A"))) (.meet (.var "A") (.var "A")))) (.atom (.sub (.neg (.var "A")) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (neg (join A A)) (meet A A)) (sub (neg A) A)))" ∧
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
  have step : ∀ (v0 : Prop), ((¬ (v0 ∨ v0)) → (v0 ∧ v0)) → ((¬ v0) → v0) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result1
end Case1
end Support1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.neg (.var "A")) (.var "A"))) (.univ "B" .S (.atom (.sub (.neg (.join (.var "A") (.var "B"))) (.meet (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (sub (neg A) A) (all B S (sub (neg (join A B)) (meet A B)))))" ∧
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
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result1
end Case1
end Bridge2
namespace Case2
def conclusion : Formula := (.univ "A" .S (.iff (.univ "B" .S (.atom (.sub (.neg (.meet (.var "A") (.var "B"))) (.join (.var "A") (.var "B"))))) (.univ "B" .S (.atom (.sub (.neg (.join (.var "A") (.var "B"))) (.meet (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
theorem result2 : conclusion.text = "(all A S (iff (all B S (sub (neg (meet A B)) (join A B))) (all B S (sub (neg (join A B)) (meet A B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Bridge2.Case0.result0.2.2 s).2
  have secondLaw := (Bridge2.Case1.result1.2.2 s).2
  unfold Bridge2.Case0.conclusion at firstLaw
  unfold Bridge2.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  exact (firstLaw v trivial).symm.trans (secondLaw v trivial)
#print axioms result2
end Case2
namespace Bridge3
namespace Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.join (.var "A") (.var "B")) (.meet (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (same A (neg A)) (sub (join A B) (meet A B)))))" ∧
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
  have step : ∀ (v0 v1 : Prop), (v0 ↔ (¬ v0)) → ((v0 ∨ v1) → (v0 ∧ v1)) := by
    intro v0 v1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (h0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.var "A") (.neg (.var "A"))) (.meet (.var "A") (.neg (.var "A"))))) (.atom (.same (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join A (neg A)) (meet A (neg A))) (same A (neg A))))" ∧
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
  have step : ∀ (v0 : Prop), ((v0 ∨ (¬ v0)) → (v0 ∧ (¬ v0))) → (v0 ↔ (¬ v0)) := by
    intro v0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (h0 x)
#print axioms result1
end Case1
end Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.same (.var "A") (.neg (.var "A")))) (.univ "B" .S (.atom (.sub (.join (.var "A") (.var "B")) (.meet (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (same A (neg A)) (all B S (sub (join A B) (meet A B)))))" ∧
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
  · intro h; exact secondLaw v trivial (h (fun z => ¬ v z) trivial)
#print axioms result0
end Case0
namespace Support1
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.same (.var "A") (.neg (.var "A")))) (.atom (.sub (.join (.var "A") (.var "B")) (.cl (.meet (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (same A (neg A)) (sub (join A B) (cl (meet A B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (v1 z))))
  intro x
  have step : ∀ (v0 v1 b0 : Prop), (v0 ↔ (¬ v0)) → (b0 → (¬ (v0 ∧ v1))) → ((v0 ∨ v1) → (¬ b0)) := by
    intro v0 v1 b0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (v1 z)))) x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.var "A") (.neg (.var "A"))) (.cl (.meet (.var "A") (.neg (.var "A")))))) (.atom (.same (.var "A") (.neg (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join A (neg A)) (cl (meet A (neg A)))) (same A (neg A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z)))))
  have lemma0 : ∀ x, True → b0 x := by
    apply MDA.Modal.lift s (U := fun x => True) (A := fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) s.total
    intro x hx
    have step : ∀ (v0 b0 : Prop), ((v0 ∨ (¬ v0)) → (¬ b0)) → (b0 → (¬ (v0 ∧ (¬ v0)))) → True → (¬ (v0 ∧ (¬ v0))) := by
      intro v0 b0
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) hx
  intro x
  have step : ∀ (v0 b0 : Prop), ((v0 ∨ (¬ v0)) → (¬ b0)) → (b0 → (¬ (v0 ∧ (¬ v0)))) → (True → b0) → (v0 ↔ (¬ v0)) := by
    intro v0 b0
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (v0 z))))) x) (lemma0 x)
#print axioms result1
end Case1
end Support1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.same (.var "A") (.neg (.var "A")))) (.univ "B" .S (.atom (.sub (.join (.var "A") (.var "B")) (.cl (.meet (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (same A (neg A)) (all B S (sub (join A B) (cl (meet A B))))))" ∧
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
  · intro h; exact secondLaw v trivial (h (fun z => ¬ v z) trivial)
#print axioms result1
end Case1
end Bridge3
namespace Case3
def conclusion : Formula := (.univ "A" .S (.iff (.univ "B" .S (.atom (.sub (.join (.var "A") (.var "B")) (.meet (.var "A") (.var "B"))))) (.univ "B" .S (.atom (.sub (.join (.var "A") (.var "B")) (.cl (.meet (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result3 : conclusion.text = "(all A S (iff (all B S (sub (join A B) (meet A B))) (all B S (sub (join A B) (cl (meet A B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Bridge3.Case0.result0.2.2 s).2
  have secondLaw := (Bridge3.Case1.result1.2.2 s).2
  unfold Bridge3.Case0.conclusion at firstLaw
  unfold Bridge3.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  exact (firstLaw v trivial).symm.trans (secondLaw v trivial)
#print axioms result3
end Case3
namespace Bridge4
namespace Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.closed (.interior (.var "A")))) (.atom (.sub (.cl (.interior (.meet (.var "A") (.var "B")))) (.interior (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (closed (int A)) (sub (cl (int (meet A B))) (int (join A B))))))" ∧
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
  let b2 : X → Prop := I s (fun z => ((v0 z) ∧ (v1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  let b4 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => ((v0 z) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∧ v1)) → (b3 → (¬ b2)) → (b4 → (v0 ∨ v1)) → (True ∧ b0) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∧ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∧ v1)) → (b3 → (¬ b2)) → (b4 → (v0 ∨ v1)) → (True ∧ b2) → v0 := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) hx
  have lemma2 : ∀ x, (True ∧ (b1 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (b2 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∧ v1)) → (b3 → (¬ b2)) → (b4 → (v0 ∨ v1)) → ((True ∧ b2) → b0) → (True ∧ b1) → (¬ b2) := by
      intro v0 v1 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (lemma1 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 b4 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∧ v1)) → (b3 → (¬ b2)) → (b4 → (v0 ∨ v1)) → ((True ∧ b0) → b4) → ((True ∧ b1) → b3) → ((¬ b3) → b4) := by
    intro v0 v1 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (lemma0 x) (lemma2 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.interior (.meet (.var "A") (.var "A")))) (.interior (.join (.var "A") (.var "A"))))) (.atom (.closed (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (cl (int (meet A A))) (int (join A A))) (closed (int A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => ((v0 z) ∧ (v0 z)))
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => ((v0 z) ∨ (v0 z)))
  let b3 : X → Prop := I s (fun z => (v0 z))
  let b4 : X → Prop := I s (fun z => (¬ (b3 z)))
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∨ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), ((¬ b1) → b2) → (b0 → (v0 ∧ v0)) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v0)) → (b3 → v0) → (b4 → (¬ b3)) → (True ∧ b2) → v0 := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => ((v0 z) ∧ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b3 z))) x) hx
  have lemma2 : ∀ x, (True ∧ (b3 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => ((v0 z) ∧ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), ((¬ b1) → b2) → (b0 → (v0 ∧ v0)) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v0)) → (b3 → v0) → (b4 → (¬ b3)) → (True ∧ b3) → (v0 ∧ v0) := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => ((v0 z) ∧ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b3 z))) x) hx
  have lemma3 : ∀ x, (True ∧ (b1 x)) → b4 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (b3 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), ((¬ b1) → b2) → (b0 → (v0 ∧ v0)) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v0)) → (b3 → v0) → (b4 → (¬ b3)) → ((True ∧ b3) → b0) → (True ∧ b1) → (¬ b3) := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => ((v0 z) ∧ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b3 z))) x) (lemma2 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), ((¬ b1) → b2) → (b0 → (v0 ∧ v0)) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v0)) → (b3 → v0) → (b4 → (¬ b3)) → ((True ∧ b2) → b3) → ((True ∧ b1) → b4) → ((¬ b3) → b4) := by
    intro v0 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => ((v0 z) ∧ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b3 z))) x) (lemma1 x) (lemma3 x)
#print axioms result1
end Case1
end Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.closed (.interior (.var "A")))) (.univ "B" .S (.atom (.sub (.cl (.interior (.meet (.var "A") (.var "B")))) (.interior (.join (.var "A") (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (closed (int A)) (all B S (sub (cl (int (meet A B))) (int (join A B))))))" ∧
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
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.closed (.interior (.var "A")))) (.atom (.sub (.cl (.interior (.meet (.var "A") (.var "B")))) (.join (.interior (.var "A")) (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (closed (int A)) (sub (cl (int (meet A B))) (join (int A) B)))))" ∧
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
  let b2 : X → Prop := I s (fun z => ((v0 z) ∧ (v1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∧ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∧ v1)) → (b3 → (¬ b2)) → (True ∧ b2) → v0 := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (b2 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∧ v1)) → (b3 → (¬ b2)) → ((True ∧ b2) → b0) → (True ∧ b1) → (¬ b2) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), ((¬ b0) → b1) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∧ v1)) → (b3 → (¬ b2)) → ((True ∧ b1) → b3) → ((¬ b3) → (b0 ∨ v1)) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.interior (.meet (.var "A") (.interior (.var "A"))))) (.join (.interior (.var "A")) (.interior (.var "A"))))) (.atom (.closed (.interior (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (cl (int (meet A (int A)))) (join (int A) (int A))) (closed (int A))))" ∧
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
  let b1 : X → Prop := I s (fun z => ((v0 z) ∧ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b1 z)))
  let b3 : X → Prop := I s (fun z => (¬ (b0 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => ((v0 z) ∧ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (v0 z))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b2) → (b0 ∨ b0)) → (b0 → v0) → (b1 → (v0 ∧ b0)) → (b2 → (¬ b1)) → (b3 → (¬ b0)) → (True ∧ b0) → (v0 ∧ b0) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => ((v0 z) ∧ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b0 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b1 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b2) → (b0 ∨ b0)) → (b0 → v0) → (b1 → (v0 ∧ b0)) → (b2 → (¬ b1)) → (b3 → (¬ b0)) → ((True ∧ b0) → b1) → (True ∧ b2) → (¬ b0) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => ((v0 z) ∧ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((¬ b2) → (b0 ∨ b0)) → (b0 → v0) → (b1 → (v0 ∧ b0)) → (b2 → (¬ b1)) → (b3 → (¬ b0)) → ((True ∧ b2) → b3) → ((¬ b0) → b3) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => ((v0 z) ∧ (b0 z))) x) (iSub s (fun z => (¬ (b1 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (lemma1 x)
#print axioms result1
end Case1
end Support1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.closed (.interior (.var "A")))) (.univ "B" .S (.atom (.sub (.cl (.interior (.meet (.var "A") (.var "B")))) (.join (.interior (.var "A")) (.var "B")))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (closed (int A)) (all B S (sub (cl (int (meet A B))) (join (int A) B)))))" ∧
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
  · intro h; exact secondLaw v trivial (h (I s v) trivial)
#print axioms result1
end Case1
end Bridge4
namespace Case4
def conclusion : Formula := (.univ "A" .S (.iff (.univ "B" .S (.atom (.sub (.cl (.interior (.meet (.var "A") (.var "B")))) (.interior (.join (.var "A") (.var "B")))))) (.univ "B" .S (.atom (.sub (.cl (.interior (.meet (.var "A") (.var "B")))) (.join (.interior (.var "A")) (.var "B")))))))
set_option maxHeartbeats 2400000 in
theorem result4 : conclusion.text = "(all A S (iff (all B S (sub (cl (int (meet A B))) (int (join A B)))) (all B S (sub (cl (int (meet A B))) (join (int A) B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Bridge4.Case0.result0.2.2 s).2
  have secondLaw := (Bridge4.Case1.result1.2.2 s).2
  unfold Bridge4.Case0.conclusion at firstLaw
  unfold Bridge4.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  exact (firstLaw v trivial).symm.trans (secondLaw v trivial)
#print axioms result4
end Case4
namespace Bridge5
namespace Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.join (.var "A") (.var "B")) (.cl (.join (.neg (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (cl (neg A))) (sub (join A B) (cl (join (neg A) B))))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ ((¬ (v0 z)) ∨ (v1 z))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ ((¬ (v0 z)) ∨ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (v0 → (¬ b0)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ ((¬ v0) ∨ v1))) → (True ∧ b1) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((¬ (v0 z)) ∨ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (v0 → (¬ b0)) → (b0 → (¬ (¬ v0))) → (b1 → (¬ ((¬ v0) ∨ v1))) → ((True ∧ b1) → b0) → ((v0 ∨ v1) → (¬ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => (¬ ((¬ (v0 z)) ∨ (v1 z)))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.var "A") (.neg (.var "A"))) (.cl (.join (.neg (.var "A")) (.neg (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join A (neg A)) (cl (join (neg A) (neg A)))) (sub A (cl (neg A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ ((¬ (v0 z)) ∨ (¬ (v0 z)))))
  let b1 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ ((¬ (v0 z)) ∨ (¬ (v0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), ((v0 ∨ (¬ v0)) → (¬ b0)) → (b0 → (¬ ((¬ v0) ∨ (¬ v0)))) → (b1 → (¬ (¬ v0))) → (True ∧ b1) → (¬ ((¬ v0) ∨ (¬ v0))) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ ((¬ (v0 z)) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((v0 ∨ (¬ v0)) → (¬ b0)) → (b0 → (¬ ((¬ v0) ∨ (¬ v0)))) → (b1 → (¬ (¬ v0))) → ((True ∧ b1) → b0) → (v0 → (¬ b1)) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ ((¬ (v0 z)) ∨ (¬ (v0 z))))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
end Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.univ "B" .S (.atom (.sub (.join (.var "A") (.var "B")) (.cl (.join (.neg (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (sub A (cl (neg A))) (all B S (sub (join A B) (cl (join (neg A) B))))))" ∧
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
  · intro h; exact secondLaw v trivial (h (fun z => ¬ v z) trivial)
#print axioms result0
end Case0
namespace Support1
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.meet (.var "A") (.var "B")) (.neg (.interior (.meet (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (cl (neg A))) (sub (meet A B) (neg (int (meet A B)))))))" ∧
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
  let b1 : X → Prop := I s (fun z => ((v0 z) ∧ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (¬ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∧ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (v0 → (¬ b0)) → (b0 → (¬ (¬ v0))) → (b1 → (v0 ∧ v1)) → (True ∧ b1) → (¬ (¬ v0)) := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (v0 → (¬ b0)) → (b0 → (¬ (¬ v0))) → (b1 → (v0 ∧ v1)) → ((True ∧ b1) → b0) → ((v0 ∧ v1) → (¬ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.var "A") (.var "A")) (.neg (.interior (.meet (.var "A") (.var "A")))))) (.atom (.sub (.var "A") (.cl (.neg (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (meet A A) (neg (int (meet A A)))) (sub A (cl (neg A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => ((v0 z) ∧ (v0 z)))
  let b1 : X → Prop := I s (fun z => (¬ (¬ (v0 z))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => ((v0 z) ∧ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (¬ (v0 z))))))
    intro x hx
    have step : ∀ (v0 b0 b1 : Prop), ((v0 ∧ v0) → (¬ b0)) → (b0 → (v0 ∧ v0)) → (b1 → (¬ (¬ v0))) → (True ∧ b1) → (v0 ∧ v0) := by
      intro v0 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => ((v0 z) ∧ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 : Prop), ((v0 ∧ v0) → (¬ b0)) → (b0 → (v0 ∧ v0)) → (b1 → (¬ (¬ v0))) → ((True ∧ b1) → b0) → (v0 → (¬ b1)) := by
    intro v0 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (h0 x) (iSub s (fun z => ((v0 z) ∧ (v0 z))) x) (iSub s (fun z => (¬ (¬ (v0 z)))) x) (lemma0 x)
#print axioms result1
end Case1
end Support1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.neg (.interior (.meet (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (sub A (cl (neg A))) (all B S (sub (meet A B) (neg (int (meet A B)))))))" ∧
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
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result1
end Case1
end Bridge5
namespace Case5
def conclusion : Formula := (.univ "A" .S (.iff (.univ "B" .S (.atom (.sub (.join (.var "A") (.var "B")) (.cl (.join (.neg (.var "A")) (.var "B")))))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.neg (.interior (.meet (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
theorem result5 : conclusion.text = "(all A S (iff (all B S (sub (join A B) (cl (join (neg A) B)))) (all B S (sub (meet A B) (neg (int (meet A B)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Bridge5.Case0.result0.2.2 s).2
  have secondLaw := (Bridge5.Case1.result1.2.2 s).2
  unfold Bridge5.Case0.conclusion at firstLaw
  unfold Bridge5.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  exact (firstLaw v trivial).symm.trans (secondLaw v trivial)
#print axioms result5
end Case5
namespace Bridge6
namespace Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.interior (.cl (.var "A"))))) (.atom (.sub (.meet (.var "A") (.var "B")) (.interior (.cl (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (int (cl A))) (sub (meet A B) (int (cl (join A B)))))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (v1 z))))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∨ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∨ v1))) → (b3 → (¬ b2)) → (True ∧ b2) → (¬ v0) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (b2 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∨ v1))) → (b3 → (¬ b2)) → ((True ∧ b2) → b0) → (True ∧ b1) → (¬ b2) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → (¬ (v0 ∨ v1))) → (b3 → (¬ b2)) → ((True ∧ b1) → b3) → ((v0 ∧ v1) → b3) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.var "A") (.var "A")) (.interior (.cl (.join (.var "A") (.var "A")))))) (.atom (.sub (.var "A") (.interior (.cl (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (meet A A) (int (cl (join A A)))) (sub A (int (cl A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 h0
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at h0 ⊢
  let b0 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (v0 z))))
  let b1 : X → Prop := I s (fun z => (¬ (b0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ ((v0 z) ∨ (v0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∧ v0) → b1) → (b0 → (¬ (v0 ∨ v0))) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → (b3 → (¬ b2)) → (True ∧ b2) → (¬ (v0 ∨ v0)) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∨ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma2 : ∀ x, (True ∧ (b1 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (b2 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∧ v0) → b1) → (b0 → (¬ (v0 ∨ v0))) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → (b3 → (¬ b2)) → ((True ∧ b2) → b0) → (True ∧ b1) → (¬ b2) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∨ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma1 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∧ v0) → b1) → (b0 → (¬ (v0 ∨ v0))) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → (b3 → (¬ b2)) → ((True ∧ b1) → b3) → (v0 → b3) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ ((v0 z) ∨ (v0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma2 x)
#print axioms result1
end Case1
end Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.interior (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.interior (.cl (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (sub A (int (cl A))) (all B S (sub (meet A B) (int (cl (join A B)))))))" ∧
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
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.interior (.cl (.var "A"))))) (.atom (.sub (.meet (.var "A") (.var "B")) (.interior (.join (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (int (cl A))) (sub (meet A B) (int (join (cl A) B))))))" ∧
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
  let b2 : X → Prop := I s (fun z => ((¬ (b0 z)) ∨ (v1 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => ((¬ (b0 z)) ∨ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → ((¬ b0) ∨ v1)) → (True ∧ b1) → ((¬ b0) ∨ v1) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (v1 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → b1) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → ((¬ b0) ∨ v1)) → ((True ∧ b1) → b2) → ((v0 ∧ v1) → b2) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (v1 z))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.var "A") (.var "A")) (.interior (.join (.cl (.var "A")) (.var "A"))))) (.atom (.sub (.var "A") (.interior (.cl (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (meet A A) (int (join (cl A) A))) (sub A (int (cl A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => ((¬ (b0 z)) ∨ (v0 z)))
  let b2 : X → Prop := I s (fun z => (¬ (b0 z)))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => ((¬ (b0 z)) ∨ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), ((v0 ∧ v0) → b1) → (b0 → (¬ v0)) → (b1 → ((¬ b0) ∨ v0)) → (b2 → (¬ b0)) → (True ∧ b1) → (¬ b0) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((v0 ∧ v0) → b1) → (b0 → (¬ v0)) → (b1 → ((¬ b0) ∨ v0)) → (b2 → (¬ b0)) → ((True ∧ b1) → b2) → (v0 → b2) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => ((¬ (b0 z)) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (lemma0 x)
#print axioms result1
end Case1
end Support1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.interior (.cl (.var "A"))))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.interior (.join (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (sub A (int (cl A))) (all B S (sub (meet A B) (int (join (cl A) B))))))" ∧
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
  · intro h; exact secondLaw v trivial (h v trivial)
#print axioms result1
end Case1
end Bridge6
namespace Case6
def conclusion : Formula := (.univ "A" .S (.iff (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.interior (.cl (.join (.var "A") (.var "B"))))))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.interior (.join (.cl (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result6 : conclusion.text = "(all A S (iff (all B S (sub (meet A B) (int (cl (join A B))))) (all B S (sub (meet A B) (int (join (cl A) B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Bridge6.Case0.result0.2.2 s).2
  have secondLaw := (Bridge6.Case1.result1.2.2 s).2
  unfold Bridge6.Case0.conclusion at firstLaw
  unfold Bridge6.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  exact (firstLaw v trivial).symm.trans (secondLaw v trivial)
#print axioms result6
end Case6
namespace Bridge7
namespace Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.cl (.interior (.var "A"))))) (.atom (.sub (.meet (.var "A") (.var "B")) (.cl (.interior (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (cl (int A))) (sub (meet A B) (cl (int (join A B)))))))" ∧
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
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ b2)) → (True ∧ b0) → (v0 ∨ v1) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b3 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b2 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ b2)) → ((True ∧ b0) → b2) → (True ∧ b3) → (¬ b0) := by
      intro v0 v1 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (v0 ∨ v1)) → (b3 → (¬ b2)) → ((True ∧ b3) → b1) → ((v0 ∧ v1) → (¬ b3)) := by
    intro v0 v1 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.meet (.var "A") (.var "A")) (.cl (.interior (.join (.var "A") (.var "A")))))) (.atom (.sub (.var "A") (.cl (.interior (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (meet A A) (cl (int (join A A)))) (sub A (cl (int A)))))" ∧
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
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∧ v0) → (¬ b1)) → (b0 → (v0 ∨ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (True ∧ b0) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  have lemma3 : ∀ x, (True ∧ (b3 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b3 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b2 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∧ v0) → (¬ b1)) → (b0 → (v0 ∨ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → ((True ∧ b0) → b2) → (True ∧ b3) → (¬ b0) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), ((v0 ∧ v0) → (¬ b1)) → (b0 → (v0 ∨ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → ((True ∧ b3) → b1) → (v0 → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => ((v0 z) ∨ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma3 x)
#print axioms result1
end Case1
end Support0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.cl (.interior (.var "A"))))) (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.cl (.interior (.join (.var "A") (.var "B")))))))))
set_option maxHeartbeats 2400000 in
theorem result0 : conclusion.text = "(all A S (iff (sub A (cl (int A))) (all B S (sub (meet A B) (cl (int (join A B)))))))" ∧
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
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.cl (.interior (.var "A"))))) (.atom (.sub (.join (.var "A") (.var "B")) (.cl (.join (.interior (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (imp (sub A (cl (int A))) (sub (join A B) (cl (join (int A) B))))))" ∧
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
  let b2 : X → Prop := I s (fun z => (¬ ((b0 z) ∨ (v1 z))))
  have lemma0 : ∀ x, (True ∧ (b2 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((b0 z) ∨ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ (b0 ∨ v1))) → (True ∧ b2) → (¬ b0) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((b0 z) ∨ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (v0 → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ (b0 ∨ v1))) → ((True ∧ b2) → b1) → ((v0 ∨ v1) → (¬ b2)) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ ((b0 z) ∨ (v1 z)))) x) (lemma0 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.join (.var "A") (.interior (.var "A"))) (.cl (.join (.interior (.var "A")) (.interior (.var "A")))))) (.atom (.sub (.var "A") (.cl (.interior (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (join A (int A)) (cl (join (int A) (int A)))) (sub A (cl (int A)))))" ∧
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
  let b1 : X → Prop := I s (fun z => (¬ ((b0 z) ∨ (b0 z))))
  let b2 : X → Prop := I s (fun z => (¬ (b0 z)))
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ ((b0 z) ∨ (b0 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 : Prop), ((v0 ∨ b0) → (¬ b1)) → (b0 → v0) → (b1 → (¬ (b0 ∨ b0))) → (b2 → (¬ b0)) → (True ∧ b2) → (¬ (b0 ∨ b0)) := by
      intro v0 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b0 z) ∨ (b0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 : Prop), ((v0 ∨ b0) → (¬ b1)) → (b0 → v0) → (b1 → (¬ (b0 ∨ b0))) → (b2 → (¬ b0)) → ((True ∧ b2) → b1) → (v0 → (¬ b2)) := by
    intro v0 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ ((b0 z) ∨ (b0 z)))) x) (iSub s (fun z => (¬ (b0 z))) x) (lemma1 x)
#print axioms result1
end Case1
end Support1
namespace Case1
def conclusion : Formula := (.univ "A" .S (.iff (.atom (.sub (.var "A") (.cl (.interior (.var "A"))))) (.univ "B" .S (.atom (.sub (.join (.var "A") (.var "B")) (.cl (.join (.interior (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result1 : conclusion.text = "(all A S (iff (sub A (cl (int A))) (all B S (sub (join A B) (cl (join (int A) B))))))" ∧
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
  · intro h; exact secondLaw v trivial (h (I s v) trivial)
#print axioms result1
end Case1
end Bridge7
namespace Case7
def conclusion : Formula := (.univ "A" .S (.iff (.univ "B" .S (.atom (.sub (.meet (.var "A") (.var "B")) (.cl (.interior (.join (.var "A") (.var "B"))))))) (.univ "B" .S (.atom (.sub (.join (.var "A") (.var "B")) (.cl (.join (.interior (.var "A")) (.var "B"))))))))
set_option maxHeartbeats 2400000 in
theorem result7 : conclusion.text = "(all A S (iff (all B S (sub (meet A B) (cl (int (join A B))))) (all B S (sub (join A B) (cl (join (int A) B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  have firstLaw := (Bridge7.Case0.result0.2.2 s).2
  have secondLaw := (Bridge7.Case1.result1.2.2 s).2
  unfold Bridge7.Case0.conclusion at firstLaw
  unfold Bridge7.Case1.conclusion at secondLaw
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, allowed, Value] at firstLaw secondLaw ⊢
  intro v _
  exact (firstLaw v trivial).symm.trans (secondLaw v trivial)
#print axioms result7
end Case7
