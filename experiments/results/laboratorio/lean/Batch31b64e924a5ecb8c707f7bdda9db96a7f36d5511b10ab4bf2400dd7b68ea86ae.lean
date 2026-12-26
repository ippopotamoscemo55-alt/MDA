import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Case0
def conclusion : Formula := (.univ "A" .O (.univ "B" .S (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.join (.var "A") (.interior (.var "B")))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 2
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 1)
def v1 (x : Fin 2) : Prop := (x.val = 0)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A O (all B S (sub (int (join A B)) (join A (int B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 2) frame.space).2
  unfold conclusion at bad
  have d0 : frame.space.opens v0 := by
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
  specialize bad v0 d0
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .C (.univ "B" .S (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.join (.var "A") (.interior (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A C (all B S (sub (int (join A B)) (join A (int B)))))" ∧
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
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .O (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.join (.var "A") (.interior (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B O (sub (int (join A B)) (join A (int B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (v1 z))
  let b1 : X → Prop := I s (fun z => ((v0 z) ∨ (v1 z)))
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (v1 → b0) → (b0 → v1) → (b1 → (v0 ∨ v1)) → (b1 → (v0 ∨ b0)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) ((openTest s _).mp d1 x) (iSub s (fun z => (v1 z)) x) (iSub s (fun z => ((v0 z) ∨ (v1 z))) x)
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.univ "B" .C (.atom (.sub (.interior (.join (.var "A") (.var "B"))) (.join (.var "A") (.interior (.var "B")))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 2
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 1)
def v1 (x : Fin 2) : Prop := (x.val = 0)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (all B C (sub (int (join A B)) (join A (int B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 2) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  have d1 : frame.space.opens (fun x => ¬ v1 x) := by
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
  specialize bad v1 d1
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result3
end Case3
namespace Case4
def conclusion : Formula := (.univ "A" .O (.univ "B" .S (.atom (.sub (.join (.var "A") (.interior (.var "B"))) (.interior (.join (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result4 : conclusion.text = "(all A O (all B S (sub (join A (int B)) (int (join A B)))))" ∧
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
#print axioms result4
end Case4
namespace Case5
def conclusion : Formula := (.univ "A" .C (.univ "B" .S (.atom (.sub (.join (.var "A") (.interior (.var "B"))) (.interior (.join (.var "A") (.var "B")))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 2
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 0)
def v1 (x : Fin 2) : Prop := False
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result5 : conclusion.text = "(all A C (all B S (sub (join A (int B)) (int (join A B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 2) frame.space).2
  unfold conclusion at bad
  have d0 : frame.space.opens (fun x => ¬ v0 x) := by
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
  specialize bad v0 d0
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result5
end Case5
namespace Case6
def conclusion : Formula := (.univ "A" .S (.univ "B" .O (.atom (.sub (.join (.var "A") (.interior (.var "B"))) (.interior (.join (.var "A") (.var "B")))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 3
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 0)
def v1 (x : Fin 2) : Prop := False
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result6 : conclusion.text = "(all A S (all B O (sub (join A (int B)) (int (join A B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 2) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  have d1 : frame.space.opens v1 := by
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
  specialize bad v1 d1
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result6
end Case6
namespace Case7
def conclusion : Formula := (.univ "A" .S (.univ "B" .C (.atom (.sub (.join (.var "A") (.interior (.var "B"))) (.interior (.join (.var "A") (.var "B")))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 2
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 0)
def v1 (x : Fin 2) : Prop := (x.val = 0)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result7 : conclusion.text = "(all A S (all B C (sub (join A (int B)) (int (join A B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 2) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  have d1 : frame.space.opens (fun x => ¬ v1 x) := by
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
  specialize bad v1 d1
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result7
end Case7
