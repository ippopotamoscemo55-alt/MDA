import Reindex
import Transfer
import Projection
import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Case0
open MDA.Projection
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A"))))))))
def body : Formula := (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.interior (.var "B")))) (.meet (.var "A") (.interior (.join (.var "B") (.var "A")))))))
namespace Big
def row (x : Fin 4) : Nat := if x.val = 0 then 15 else if x.val = 1 then 10 else if x.val = 2 then 12 else 8
def rel (x y : Fin 4) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 4) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 4) : Prop := (x.val = 0 ∨ x.val = 2)
def v1 (x : Fin 4) : Prop := (x.val = 2 ∨ x.val = 3)
end Big
namespace Tiny
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 2
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 0)
end Tiny
def project (x : Fin 4) : Fin 2 := if x.val = 0 then 0 else if x.val = 1 then 1 else if x.val = 2 then 0 else 1
set_option maxHeartbeats 4000000 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (cl (meet A (int B))) (meet A (int (join B A))))))" ∧
    conclusion.ok (fun _ => none) = true ∧ conclusion = .univ "A" .S body ∧ ¬ expressible body := by
  refine ⟨rfl, by decide, rfl, ?_⟩
  apply obstruction Big.frame Tiny.frame project Big.v0 Tiny.v0
  · constructor <;> try simp only [Big.frame, Tiny.frame, Big.rel, Tiny.rel]
    all_goals (try simp only [← Classical.not_forall_not]) <;> decide
  · unfold Big.v0 Tiny.v0; decide
  · intro h
    unfold query body at h
    specialize h Big.v1 trivial
    apply absurd h
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalI, Big.frame, Big.rel, Big.v0, Big.v1] <;> decide
  · unfold query body
    intro B _
    change Fin 2 → Prop at B
    have casesB : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have eqB : B = (fun i => (i = 0 ∧ B 0) ∨ (i = 1 ∧ B 1)) := by
      funext i
      apply propext
      rcases casesB i with rfl | rfl <;> simp (config := {decide := true})
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalI, Tiny.frame, Tiny.rel, Tiny.v0]
    rw [eqB]
    by_cases h0 : B 0 <;> by_cases h1 : B 1 <;> simp (config := {decide := true}) only [h0, h1] <;> decide
#print axioms result0
end Case0
namespace Case1
open MDA.Projection
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.join (.var "A") (.cl (.meet (.var "B") (.var "A")))) (.interior (.join (.var "A") (.cl (.var "B"))))))))
def body : Formula := (.univ "B" .S (.atom (.sub (.join (.var "A") (.cl (.meet (.var "B") (.var "A")))) (.interior (.join (.var "A") (.cl (.var "B")))))))
namespace Big
def row (x : Fin 4) : Nat := if x.val = 0 then 15 else if x.val = 1 then 10 else if x.val = 2 then 12 else 8
def rel (x y : Fin 4) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 4) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 4) : Prop := (x.val = 1 ∨ x.val = 3)
def v1 (x : Fin 4) : Prop := (x.val = 1)
end Big
namespace Tiny
def row (x : Fin 2) : Nat := if x.val = 0 then 3 else 2
def rel (x y : Fin 2) : Prop := (row x).testBit y.val = true
set_option maxHeartbeats 2400000 in
def frame : Frame (Fin 2) := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩
def v0 (x : Fin 2) : Prop := (x.val = 1)
end Tiny
def project (x : Fin 4) : Fin 2 := if x.val = 0 then 0 else if x.val = 1 then 1 else if x.val = 2 then 0 else 1
set_option maxHeartbeats 4000000 in
theorem result1 : conclusion.text = "(all A S (all B S (sub (join A (cl (meet B A))) (int (join A (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧ conclusion = .univ "A" .S body ∧ ¬ expressible body := by
  refine ⟨rfl, by decide, rfl, ?_⟩
  apply obstruction Big.frame Tiny.frame project Big.v0 Tiny.v0
  · constructor <;> try simp only [Big.frame, Tiny.frame, Big.rel, Tiny.rel]
    all_goals (try simp only [← Classical.not_forall_not]) <;> decide
  · unfold Big.v0 Tiny.v0; decide
  · intro h
    unfold query body at h
    specialize h Big.v1 trivial
    apply absurd h
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalI, Big.frame, Big.rel, Big.v0, Big.v1] <;> decide
  · unfold query body
    intro B _
    change Fin 2 → Prop at B
    have casesB : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have eqB : B = (fun i => (i = 0 ∧ B 0) ∨ (i = 1 ∧ B 1)) := by
      funext i
      apply propext
      rcases casesB i with rfl | rfl <;> simp (config := {decide := true})
    simp (config := {decide := true}) only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, Frame.evalI, Tiny.frame, Tiny.rel, Tiny.v0]
    rw [eqB]
    by_cases h0 : B 0 <;> by_cases h1 : B 1 <;> simp (config := {decide := true}) only [h0, h1] <;> decide
#print axioms result1
end Case1
