import Projection
import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.cl (.var "A")) (.var "B"))))))
def row (x : Fin 1) : Nat := 1
def rel (x y : Fin 1) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 1) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 1) : Prop := (x.val = 0)
def v1 (x : Fin 1) : Prop := False
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (join (int A) B) (meet (cl A) B))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 1) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.cl (.var "A")) (.var "B")))))))
def row (x : Fin 1) : Nat := 1
def rel (x y : Fin 1) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 1) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 1) : Prop := False
def v1 (x : Fin 1) : Prop := (x.val = 0)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A S (all B S (imp (sub A (cl (neg A))) (sub (join (int A) B) (meet (cl A) B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 1) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.neg (.var "A")) (.cl (.var "A")))) (.atom (.sub (.join (.interior (.var "A")) (.var "B")) (.meet (.cl (.var "A")) (.var "B")))))))
def row (x : Fin 1) : Nat := 1
def rel (x y : Fin 1) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 1) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 1) : Prop := (x.val = 0)
def v1 (x : Fin 1) : Prop := False
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result2 : conclusion.text = "(all A S (all B S (imp (sub (neg A) (cl A)) (sub (join (int A) B) (meet (cl A) B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 1) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.join (.cl (.var "A")) (.var "B"))) (.meet (.cl (.var "B")) (.join (.var "A") (.var "B")))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 3
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 1)
def v1 (x : Fin 2) : Prop := (x.val = 1)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result3 : conclusion.text = "(all A S (all B S (sub (int (join (cl A) B)) (meet (cl B) (join A B)))))" ∧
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
#print axioms result3
end Case3
namespace Case4
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.cl (.var "A")))))) (.atom (.sub (.interior (.join (.cl (.var "A")) (.var "B"))) (.meet (.cl (.var "B")) (.join (.var "A") (.var "B"))))))))
def row (x : Fin 3) : Nat := if x.val = 0 then 7 else if x.val = 1 then 7 else 4
def rel (x y : Fin 3) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 3) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 3) : Prop := (x.val = 1)
def v1 (x : Fin 3) : Prop := (x.val = 1 ∨ x.val = 2)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result4 : conclusion.text = "(all A S (all B S (imp (sub A (cl (neg (cl A)))) (sub (int (join (cl A) B)) (meet (cl B) (join A B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 3) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result4
end Case4
namespace Case5
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.cl (.var "A")) (.var "A"))) (.atom (.sub (.interior (.join (.cl (.var "A")) (.var "B"))) (.meet (.cl (.var "B")) (.join (.var "A") (.var "B"))))))))
def row (x : Fin 1) : Nat := 1
def rel (x y : Fin 1) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 1) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 1) : Prop := (x.val = 0)
def v1 (x : Fin 1) : Prop := False
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result5 : conclusion.text = "(all A S (all B S (imp (sub (cl A) A) (sub (int (join (cl A) B)) (meet (cl B) (join A B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 1) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result5
end Case5
namespace Case6
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.var "A") (.cl (.neg (.var "A"))))) (.atom (.sub (.interior (.join (.cl (.var "A")) (.var "B"))) (.meet (.cl (.var "B")) (.join (.var "A") (.var "B"))))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 3
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 1)
def v1 (x : Fin 2) : Prop := (x.val = 1)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result6 : conclusion.text = "(all A S (all B S (imp (sub A (cl (neg A))) (sub (int (join (cl A) B)) (meet (cl B) (join A B))))))" ∧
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
#print axioms result6
end Case6
namespace Case7
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A"))))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 2
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 1)
def v1 (x : Fin 2) : Prop := (x.val = 1)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result7 : conclusion.text = "(all A S (all B S (sub (cl (meet A (int B))) (meet A (int (join B A))))))" ∧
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
#print axioms result7
end Case7
namespace Case8
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.cl (.var "A")) (.var "A"))) (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A")))))))))
def row (x : Fin 3) : Nat := if x.val = 0 then 7 else if x.val = 1 then 2 else 4
def rel (x y : Fin 3) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 3) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 3) : Prop := (x.val = 0 ∨ x.val = 2)
def v1 (x : Fin 3) : Prop := (x.val = 2)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result8 : conclusion.text = "(all A S (all B S (imp (sub (cl A) A) (sub (cl (meet A (int B))) (meet A (int (join B A)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 3) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result8
end Case8
namespace Case9
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.cl (.interior (.var "A"))) (.interior (.var "A")))) (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A")))))))))
def row (x : Fin 3) : Nat := if x.val = 0 then 7 else if x.val = 1 then 6 else 6
def rel (x y : Fin 3) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 3) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 3) : Prop := (x.val = 1)
def v1 (x : Fin 3) : Prop := (x.val = 1 ∨ x.val = 2)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result9 : conclusion.text = "(all A S (all B S (imp (sub (cl (int A)) (int A)) (sub (cl (meet A (int B))) (meet A (int (join B A)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 3) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result9
end Case9
namespace Case10
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.sub (.cl (.interior (.cl (.var "A")))) (.interior (.var "A")))) (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A")))))))))
def row (x : Fin 3) : Nat := if x.val = 0 then 7 else if x.val = 1 then 6 else 4
def rel (x y : Fin 3) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 3) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 3) : Prop := (x.val = 1)
def v1 (x : Fin 3) : Prop := (x.val = 1 ∨ x.val = 2)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result10 : conclusion.text = "(all A S (all B S (imp (sub (cl (int (cl A))) (int A)) (sub (cl (meet A (int B))) (meet A (int (join B A)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 3) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result10
end Case10
namespace Case11
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.sub (.cl (.var "A")) (.var "A"))) (.atom (.sub (.cl (.interior (.var "A"))) (.interior (.var "A"))))) (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A")))))))))
def row (x : Fin 4) : Nat := if x.val = 0 then 15 else if x.val = 1 then 10 else if x.val = 2 then 12 else 8
def rel (x y : Fin 4) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 4) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 4) : Prop := (x.val = 0 ∨ x.val = 2)
def v1 (x : Fin 4) : Prop := (x.val = 2 ∨ x.val = 3)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result11 : conclusion.text = "(all A S (all B S (imp (and (sub (cl A) A) (sub (cl (int A)) (int A))) (sub (cl (meet A (int B))) (meet A (int (join B A)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 4) frame.space).2
  unfold conclusion at bad
  specialize bad v0 trivial
  specialize bad v1 trivial
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result11
end Case11
