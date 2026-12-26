import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Case0
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.var "A") (.cl (.interior (.var "A"))))) (.atom (.sub (.interior (.cl (.var "A"))) (.cl (.interior (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (imp (sub A (cl (int A))) (sub (int (cl A)) (cl (int A)))))" ∧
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
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → (b3 → (¬ b2)) → (True ∧ b1) → (¬ v0) := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), (v0 → (¬ b1)) → (b0 → v0) → (b1 → (¬ b0)) → (b2 → (¬ v0)) → (b3 → (¬ b2)) → ((True ∧ b1) → b2) → (b3 → (¬ b1)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma1 x)
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.cl (.var "A"))) (.cl (.interior (.var "A"))))) (.atom (.sub (.var "A") (.cl (.interior (.var "A")))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 2
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 0)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (imp (sub (int (cl A)) (cl (int A))) (sub A (cl (int A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 2) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0] <;> decide
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.neg (.var "A")) (.cl (.var "A")))) (.atom (.opened (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (imp (sub (neg A) (cl A)) (open (cl A))))" ∧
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
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.opened (.cl (.var "A")))) (.atom (.sub (.neg (.var "A")) (.cl (.var "A"))))))
def row (x : Fin 1) : Nat := 1
def rel (x y : Fin 1) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 1) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 1) : Prop := False
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (imp (open (cl A)) (sub (neg A) (cl A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 1) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0] <;> decide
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
namespace Case5
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A"))) (.atom (.sub (.cl (.interior (.var "A"))) (.var "A")))))
def row (x : Fin 3) : Nat := if x.val = 0 then 7 else if x.val = 1 then 2 else 4
def rel (x y : Fin 3) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 3) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 3) : Prop := (x.val = 2)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result5 : conclusion.text = "(all A S (imp (sub (int (cl (int A))) A) (sub (cl (int A)) A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 3) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0] <;> decide
#print axioms result5
end Case5
namespace Case6
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.cl (.var "A"))) (.var "A"))) (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A")))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result6 : conclusion.text = "(all A S (imp (sub (int (cl A)) A) (sub (int (cl (int A))) A)))" ∧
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
  let b2 : X → Prop := I s (fun z => (v0 z))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  let b4 : X → Prop := I s (fun z => (¬ (b3 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b3 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ (b2 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), (b1 → v0) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (b4 → (¬ b3)) → (True ∧ b0) → (¬ b2) := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ (b3 z))) x) hx
  have lemma4 : ∀ x, (True ∧ (b4 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b4 x))) (A := fun z => (¬ (b0 z))) (s.inter _ _ s.total (interior s (fun z => (¬ (b3 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), (b1 → v0) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (b4 → (¬ b3)) → ((True ∧ b0) → b3) → (True ∧ b4) → (¬ b0) := by
      intro v0 b0 b1 b2 b3 b4
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (lemma0 x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 b4 : Prop), (b1 → v0) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (b4 → (¬ b3)) → ((True ∧ b4) → b1) → (b4 → v0) := by
    intro v0 b0 b1 b2 b3 b4
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (b4 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (iSub s (fun z => (¬ (b3 z))) x) (lemma4 x)
#print axioms result6
end Case6
namespace Case7
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.cl (.interior (.var "A")))) (.var "A"))) (.atom (.sub (.interior (.cl (.var "A"))) (.var "A")))))
def row (x : Fin 4) : Nat := if x.val = 0 then 15 else if x.val = 1 then 10 else if x.val = 2 then 4 else 10
def rel (x y : Fin 4) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 4) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 4) : Prop := (x.val = 1 ∨ x.val = 2)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result7 : conclusion.text = "(all A S (imp (sub (int (cl (int A))) A) (sub (int (cl A)) A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 4) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0] <;> decide
#print axioms result7
end Case7
namespace Case8
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.cl (.var "A"))) (.var "A"))) (.atom (.sub (.interior (.cl (.var "A"))) (.cl (.interior (.var "A")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result8 : conclusion.text = "(all A S (imp (sub (int (cl A)) A) (sub (int (cl A)) (cl (int A)))))" ∧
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
  let b2 : X → Prop := I s (fun z => (v0 z))
  let b3 : X → Prop := I s (fun z => (¬ (b2 z)))
  have lemma1 : ∀ x, (True ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (v0 z)) (s.inter _ _ s.total (interior s (fun z => (¬ (b0 z)))))
    intro x hx
    have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b1 → v0) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → (True ∧ b1) → v0 := by
      intro v0 b0 b1 b2 b3
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) hx
  intro x
  have step : ∀ (v0 b0 b1 b2 b3 : Prop), (b1 → v0) → (b0 → (¬ v0)) → (b1 → (¬ b0)) → (b2 → v0) → (b3 → (¬ b2)) → ((True ∧ b1) → b2) → (b1 → (¬ b3)) := by
    intro v0 b0 b1 b2 b3
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (b0 x) (b1 x) (b2 x) (b3 x) (h0 x) (iSub s (fun z => (¬ (v0 z))) x) (iSub s (fun z => (¬ (b0 z))) x) (iSub s (fun z => (v0 z)) x) (iSub s (fun z => (¬ (b2 z))) x) (lemma1 x)
#print axioms result8
end Case8
namespace Case9
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.interior (.cl (.var "A"))) (.cl (.interior (.var "A"))))) (.atom (.sub (.interior (.cl (.var "A"))) (.var "A")))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 2
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 1)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result9 : conclusion.text = "(all A S (imp (sub (int (cl A)) (cl (int A))) (sub (int (cl A)) A)))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 2) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0] <;> decide
#print axioms result9
end Case9
namespace Case10
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.sub (.cl (.var "A")) (.interior (.var "A")))) (.atom (.opened (.cl (.var "A"))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result10 : conclusion.text = "(all A S (imp (sub (cl A) (int A)) (open (cl A))))" ∧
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
#print axioms result10
end Case10
namespace Case11
def conclusion : Formula := (.univ "A" .S (.imp (.atom (.opened (.cl (.var "A")))) (.atom (.sub (.cl (.var "A")) (.interior (.var "A"))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 3
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 1)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result11 : conclusion.text = "(all A S (imp (open (cl A)) (sub (cl A) (int A))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 2) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0] <;> decide
#print axioms result11
end Case11
