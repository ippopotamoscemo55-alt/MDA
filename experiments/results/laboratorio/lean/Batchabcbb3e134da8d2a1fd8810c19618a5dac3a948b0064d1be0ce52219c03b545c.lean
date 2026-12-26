import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.cl (.join (.var "A") (.neg (.var "B")))) (.join (.var "A") (.cl (.neg (.var "B"))))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 3
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 1)
def v1 (x : Fin 2) : Prop := (x.val = 0 ∨ x.val = 1)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (cl (join A (neg B))) (join A (cl (neg B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 2) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.join (.var "A") (.cl (.neg (.var "B")))) (.cl (.join (.var "A") (.neg (.var "B"))))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (sub (join A (cl (neg B))) (cl (join A (neg B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (¬ (¬ (v1 z))))
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (¬ (v1 z)))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (¬ (v1 z)))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∨ (¬ (v1 z)))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (¬ (¬ v1))) → (b1 → (¬ (v0 ∨ (¬ v1)))) → (True ∧ b1) → (¬ (¬ v1)) := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => (¬ (¬ (v1 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (¬ (v1 z))))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (¬ (¬ v1))) → (b1 → (¬ (v0 ∨ (¬ v1)))) → ((True ∧ b1) → b0) → ((v0 ∨ (¬ b0)) → (¬ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => (¬ (¬ (v1 z)))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (¬ (v1 z))))) x) (lemma0 x)
#print axioms result1
end Case1
