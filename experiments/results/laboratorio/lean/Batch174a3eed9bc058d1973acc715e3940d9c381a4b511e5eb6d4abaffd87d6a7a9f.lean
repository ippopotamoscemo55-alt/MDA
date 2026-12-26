import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Case0
def conclusion : Formula := (.univ "A" .C (.univ "B" .O (.atom (.sub (.interior (.join (.var "A") (.interior (.var "B")))) (.join (.interior (.var "A")) (.interior (.var "B")))))))
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 2
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 0)
def v1 (x : Fin 2) : Prop := (x.val = 1)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A C (all B O (sub (int (join A (int B))) (join (int A) (int B)))))" ∧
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
  have d1 : frame.space.opens v1 := by
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
  specialize bad v1 d1
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.univ "A" .C (.univ "B" .C (.atom (.sub (.interior (.join (.var "A") (.interior (.var "B")))) (.join (.interior (.var "A")) (.interior (.var "B")))))))
def row (x : Fin 3) : Nat := if x.val = 0 then 7 else if x.val = 1 then 2 else 4
def rel (x y : Fin 3) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 3) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 3) : Prop := (x.val = 0 ∨ x.val = 2)
def v1 (x : Fin 3) : Prop := (x.val = 0 ∨ x.val = 1)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result1 : conclusion.text = "(all A C (all B C (sub (int (join A (int B))) (join (int A) (int B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  have bad := (h (Fin 3) frame.space).2
  unfold conclusion at bad
  have d0 : frame.space.opens (fun x => ¬ v0 x) := by
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
  specialize bad v0 d0
  have d1 : frame.space.opens (fun x => ¬ v1 x) := by
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
  specialize bad v1 d1
  apply absurd bad
  simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalOpen, Frame.evalI, frame, rel, v0, v1] <;> decide
#print axioms result1
end Case1
