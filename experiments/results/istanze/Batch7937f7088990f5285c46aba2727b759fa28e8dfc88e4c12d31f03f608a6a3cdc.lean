import ParallelSubst
import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Seed0
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.cl (.meet (.var "A") (.cl (.var "B")))) (.meet (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (cl (meet A (cl B))) (meet (cl A) (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∧ (¬ (b0 z)))))
  let b2 : X → Prop := I s (fun z => (¬ (v0 z)))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (¬ ((v0 z) ∧ (¬ (b0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (b0 → (¬ v1)) → (b1 → (¬ (v0 ∧ (¬ b0)))) → (b2 → (¬ v0)) → (True ∧ b0) → (¬ (v0 ∧ (¬ b0))) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  have lemma1 : ∀ x, (True ∧ (b2 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b2 x))) (A := fun z => (¬ ((v0 z) ∧ (¬ (b0 z))))) (s.inter _ _ s.total (interior s (fun z => (¬ (v0 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (b0 → (¬ v1)) → (b1 → (¬ (v0 ∧ (¬ b0)))) → (b2 → (¬ v0)) → (True ∧ b2) → (¬ (v0 ∧ (¬ b0))) := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (b0 → (¬ v1)) → (b1 → (¬ (v0 ∧ (¬ b0)))) → (b2 → (¬ v0)) → ((True ∧ b0) → b1) → ((True ∧ b2) → b1) → ((¬ b1) → ((¬ b2) ∧ (¬ b0))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∧ (¬ (b0 z))))) x) (iSub s (fun z => (¬ (v0 z))) x) (lemma0 x) (lemma1 x)
#print axioms result0
end Case0
end Seed0
namespace Case0
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.cl (.meet (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))) (.meet (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B"))))))))) (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))), ("A", (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))))]
set_option maxHeartbeats 4200000 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (cl (meet (int (cl (int (cl (int (cl (int B))))))) (cl (cl (int (cl (int (cl (int (cl A)))))))))) (meet (cl (int (cl (int (cl (int (cl (int B)))))))) (cl (cl (int (cl (int (cl (int (cl A))))))))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.cl (.meet (.var "A") (.cl (.var "B")))) (.meet (.cl (.var "A")) (.cl (.var "B"))))) (.atom (.sub (.cl (.meet (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))) (.meet (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B"))))))))) (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A")))))))))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed0.Case0.result0.2.2 s)
#print axioms result0
end Case0
namespace Seed1
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.join (.var "A") (.cl (.var "B"))) (.cl (.join (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (join A (cl B)) (cl (join A B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (v1 z))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∨ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (¬ v1)) → (b1 → (¬ (v0 ∨ v1))) → (True ∧ b1) → (¬ v1) := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (¬ v1)) → (b1 → (¬ (v0 ∨ v1))) → ((True ∧ b1) → b0) → ((v0 ∨ (¬ b0)) → (¬ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (lemma0 x)
#print axioms result0
end Case0
end Seed1
namespace Case1
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.join (.var "B") (.cl (.neg (.var "A")))) (.cl (.join (.var "B") (.neg (.var "A"))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.neg (.var "A"))), ("A", (.var "B"))]
set_option maxHeartbeats 4200000 in
theorem result1 : conclusion.text = "(all A S (all B S (sub (join B (cl (neg A))) (cl (join B (neg A))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.join (.var "A") (.cl (.var "B"))) (.cl (.join (.var "A") (.var "B"))))) (.atom (.sub (.join (.var "B") (.cl (.neg (.var "A")))) (.cl (.join (.var "B") (.neg (.var "A")))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed1.Case0.result0.2.2 s)
#print axioms result1
end Case1
namespace Seed2
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.join (.var "A") (.cl (.var "B"))) (.cl (.join (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (join A (cl B)) (cl (join A B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (v1 z))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∨ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (¬ v1)) → (b1 → (¬ (v0 ∨ v1))) → (True ∧ b1) → (¬ v1) := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (¬ v1)) → (b1 → (¬ (v0 ∨ v1))) → ((True ∧ b1) → b0) → ((v0 ∨ (¬ b0)) → (¬ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (lemma0 x)
#print axioms result0
end Case0
end Seed2
namespace Case2
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.join (.cl (.interior (.var "B"))) (.cl (.neg (.interior (.cl (.var "A")))))) (.cl (.join (.cl (.interior (.var "B"))) (.neg (.interior (.cl (.var "A"))))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.neg (.interior (.cl (.var "A"))))), ("A", (.cl (.interior (.var "B"))))]
set_option maxHeartbeats 4200000 in
theorem result2 : conclusion.text = "(all A S (all B S (sub (join (cl (int B)) (cl (neg (int (cl A))))) (cl (join (cl (int B)) (neg (int (cl A))))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.join (.var "A") (.cl (.var "B"))) (.cl (.join (.var "A") (.var "B"))))) (.atom (.sub (.join (.cl (.interior (.var "B"))) (.cl (.neg (.interior (.cl (.var "A")))))) (.cl (.join (.cl (.interior (.var "B"))) (.neg (.interior (.cl (.var "A")))))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed2.Case0.result0.2.2 s)
#print axioms result2
end Case2
namespace Seed3
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.join (.var "A") (.cl (.var "B"))) (.cl (.join (.var "A") (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (join A (cl B)) (cl (join A B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => (¬ ((v0 z) ∨ (v1 z))))
  have lemma0 : ∀ x, (True ∧ (b1 x)) → b0 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b1 x))) (A := fun z => (¬ (v1 z))) (s.inter _ _ s.total (interior s (fun z => (¬ ((v0 z) ∨ (v1 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (¬ v1)) → (b1 → (¬ (v0 ∨ v1))) → (True ∧ b1) → (¬ v1) := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (¬ v1)) → (b1 → (¬ (v0 ∨ v1))) → ((True ∧ b1) → b0) → ((v0 ∨ (¬ b0)) → (¬ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => (¬ ((v0 z) ∨ (v1 z)))) x) (lemma0 x)
#print axioms result0
end Case0
end Seed3
namespace Case3
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.join (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.cl (.neg (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))) (.cl (.join (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.neg (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A")))))))))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.neg (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A")))))))))), ("A", (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))))]
set_option maxHeartbeats 4200000 in
theorem result3 : conclusion.text = "(all A S (all B S (sub (join (int (cl (int (cl (int (cl (int B))))))) (cl (neg (cl (int (cl (int (cl (int (cl A)))))))))) (cl (join (int (cl (int (cl (int (cl (int B))))))) (neg (cl (int (cl (int (cl (int (cl A)))))))))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.join (.var "A") (.cl (.var "B"))) (.cl (.join (.var "A") (.var "B"))))) (.atom (.sub (.join (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.cl (.neg (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))) (.cl (.join (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.neg (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed3.Case0.result0.2.2 s)
#print axioms result3
end Case3
namespace Seed4
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.meet (.var "A") (.var "B"))) (.meet (.var "A") (.interior (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (int (meet A B)) (meet A (int B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => ((v0 z) ∧ (v1 z)))
  let b1 : X → Prop := I s (fun z => (v1 z))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (v1 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∧ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (v0 ∧ v1)) → (b1 → v1) → (True ∧ b0) → v1 := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (v1 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (v0 ∧ v1)) → (b1 → v1) → ((True ∧ b0) → b1) → (b0 → (v0 ∧ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (v1 z)) x) (lemma0 x)
#print axioms result0
end Case0
end Seed4
namespace Case4
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.meet (.var "B") (.cl (.var "A")))) (.meet (.var "B") (.interior (.cl (.var "A"))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.cl (.var "A"))), ("A", (.var "B"))]
set_option maxHeartbeats 4200000 in
theorem result4 : conclusion.text = "(all A S (all B S (sub (int (meet B (cl A))) (meet B (int (cl A))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.interior (.meet (.var "A") (.var "B"))) (.meet (.var "A") (.interior (.var "B"))))) (.atom (.sub (.interior (.meet (.var "B") (.cl (.var "A")))) (.meet (.var "B") (.interior (.cl (.var "A")))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed4.Case0.result0.2.2 s)
#print axioms result4
end Case4
namespace Seed5
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.meet (.var "A") (.var "B"))) (.meet (.var "A") (.interior (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (int (meet A B)) (meet A (int B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => ((v0 z) ∧ (v1 z)))
  let b1 : X → Prop := I s (fun z => (v1 z))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (v1 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∧ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (v0 ∧ v1)) → (b1 → v1) → (True ∧ b0) → v1 := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (v1 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (v0 ∧ v1)) → (b1 → v1) → ((True ∧ b0) → b1) → (b0 → (v0 ∧ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (v1 z)) x) (lemma0 x)
#print axioms result0
end Case0
end Seed5
namespace Case5
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.meet (.cl (.interior (.var "B"))) (.cl (.interior (.cl (.var "A")))))) (.meet (.cl (.interior (.var "B"))) (.interior (.cl (.interior (.cl (.var "A"))))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.cl (.interior (.cl (.var "A"))))), ("A", (.cl (.interior (.var "B"))))]
set_option maxHeartbeats 4200000 in
theorem result5 : conclusion.text = "(all A S (all B S (sub (int (meet (cl (int B)) (cl (int (cl A))))) (meet (cl (int B)) (int (cl (int (cl A))))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.interior (.meet (.var "A") (.var "B"))) (.meet (.var "A") (.interior (.var "B"))))) (.atom (.sub (.interior (.meet (.cl (.interior (.var "B"))) (.cl (.interior (.cl (.var "A")))))) (.meet (.cl (.interior (.var "B"))) (.interior (.cl (.interior (.cl (.var "A")))))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed5.Case0.result0.2.2 s)
#print axioms result5
end Case5
namespace Seed6
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.meet (.var "A") (.var "B"))) (.meet (.var "A") (.interior (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (int (meet A B)) (meet A (int B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => ((v0 z) ∧ (v1 z)))
  let b1 : X → Prop := I s (fun z => (v1 z))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (v1 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∧ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (v0 ∧ v1)) → (b1 → v1) → (True ∧ b0) → v1 := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (v1 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (v0 ∧ v1)) → (b1 → v1) → ((True ∧ b0) → b1) → (b0 → (v0 ∧ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (v1 z)) x) (lemma0 x)
#print axioms result0
end Case0
end Seed6
namespace Case6
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.meet (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))) (.meet (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.interior (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A")))))))))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A")))))))))), ("A", (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))))]
set_option maxHeartbeats 4200000 in
theorem result6 : conclusion.text = "(all A S (all B S (sub (int (meet (int (cl (int (cl (int (cl (int B))))))) (cl (cl (int (cl (int (cl (int (cl A)))))))))) (meet (int (cl (int (cl (int (cl (int B))))))) (int (cl (cl (int (cl (int (cl (int (cl A)))))))))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.interior (.meet (.var "A") (.var "B"))) (.meet (.var "A") (.interior (.var "B"))))) (.atom (.sub (.interior (.meet (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))) (.meet (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.interior (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed6.Case0.result0.2.2 s)
#print axioms result6
end Case6
namespace Seed7
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.join (.var "A") (.cl (.var "B")))) (.join (.interior (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (int (join A (cl B))) (join (int A) (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => ((v0 z) ∨ (¬ (b0 z))))
  let b2 : X → Prop := I s (fun z => (v0 z))
  have lemma0 : ∀ x, ((True ∧ (b0 x)) ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b0 x)) ∧ (b1 x))) (A := fun z => (v0 z)) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (v1 z))))) (interior s (fun z => ((v0 z) ∨ (¬ (b0 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (b0 → (¬ v1)) → (b1 → (v0 ∨ (¬ b0))) → (b2 → v0) → ((True ∧ b0) ∧ b1) → v0 := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b0 z)))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (b0 → (¬ v1)) → (b1 → (v0 ∨ (¬ b0))) → (b2 → v0) → (((True ∧ b0) ∧ b1) → b2) → (b1 → (b2 ∨ (¬ b0))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b0 z)))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result0
end Case0
end Seed7
namespace Case7
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.join (.var "B") (.cl (.var "A")))) (.join (.interior (.var "B")) (.cl (.var "A")))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.var "A")), ("A", (.var "B"))]
set_option maxHeartbeats 4200000 in
theorem result7 : conclusion.text = "(all A S (all B S (sub (int (join B (cl A))) (join (int B) (cl A)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.interior (.join (.var "A") (.cl (.var "B")))) (.join (.interior (.var "A")) (.cl (.var "B"))))) (.atom (.sub (.interior (.join (.var "B") (.cl (.var "A")))) (.join (.interior (.var "B")) (.cl (.var "A"))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed7.Case0.result0.2.2 s)
#print axioms result7
end Case7
namespace Seed8
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.join (.var "A") (.cl (.var "B")))) (.join (.interior (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (int (join A (cl B))) (join (int A) (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => ((v0 z) ∨ (¬ (b0 z))))
  let b2 : X → Prop := I s (fun z => (v0 z))
  have lemma0 : ∀ x, ((True ∧ (b0 x)) ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b0 x)) ∧ (b1 x))) (A := fun z => (v0 z)) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (v1 z))))) (interior s (fun z => ((v0 z) ∨ (¬ (b0 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (b0 → (¬ v1)) → (b1 → (v0 ∨ (¬ b0))) → (b2 → v0) → ((True ∧ b0) ∧ b1) → v0 := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b0 z)))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (b0 → (¬ v1)) → (b1 → (v0 ∨ (¬ b0))) → (b2 → v0) → (((True ∧ b0) ∧ b1) → b2) → (b1 → (b2 ∨ (¬ b0))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b0 z)))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result0
end Case0
end Seed8
namespace Case8
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.join (.cl (.interior (.var "B"))) (.cl (.interior (.cl (.var "A")))))) (.join (.interior (.cl (.interior (.var "B")))) (.cl (.interior (.cl (.var "A")))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.interior (.cl (.var "A")))), ("A", (.cl (.interior (.var "B"))))]
set_option maxHeartbeats 4200000 in
theorem result8 : conclusion.text = "(all A S (all B S (sub (int (join (cl (int B)) (cl (int (cl A))))) (join (int (cl (int B))) (cl (int (cl A)))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.interior (.join (.var "A") (.cl (.var "B")))) (.join (.interior (.var "A")) (.cl (.var "B"))))) (.atom (.sub (.interior (.join (.cl (.interior (.var "B"))) (.cl (.interior (.cl (.var "A")))))) (.join (.interior (.cl (.interior (.var "B")))) (.cl (.interior (.cl (.var "A"))))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed8.Case0.result0.2.2 s)
#print axioms result8
end Case8
namespace Seed9
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.join (.var "A") (.cl (.var "B")))) (.join (.interior (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (int (join A (cl B))) (join (int A) (cl B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => (¬ (v1 z)))
  let b1 : X → Prop := I s (fun z => ((v0 z) ∨ (¬ (b0 z))))
  let b2 : X → Prop := I s (fun z => (v0 z))
  have lemma0 : ∀ x, ((True ∧ (b0 x)) ∧ (b1 x)) → b2 x := by
    apply MDA.Modal.lift s (U := fun x => ((True ∧ (b0 x)) ∧ (b1 x))) (A := fun z => (v0 z)) (s.inter _ _ (s.inter _ _ s.total (interior s (fun z => (¬ (v1 z))))) (interior s (fun z => ((v0 z) ∨ (¬ (b0 z))))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 b2 : Prop), (b0 → (¬ v1)) → (b1 → (v0 ∨ (¬ b0))) → (b2 → v0) → ((True ∧ b0) ∧ b1) → v0 := by
      intro v0 v1 b0 b1 b2
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b0 z)))) x) (iSub s (fun z => (v0 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 b2 : Prop), (b0 → (¬ v1)) → (b1 → (v0 ∨ (¬ b0))) → (b2 → v0) → (((True ∧ b0) ∧ b1) → b2) → (b1 → (b2 ∨ (¬ b0))) := by
    intro v0 v1 b0 b1 b2
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (b2 x) (iSub s (fun z => (¬ (v1 z))) x) (iSub s (fun z => ((v0 z) ∨ (¬ (b0 z)))) x) (iSub s (fun z => (v0 z)) x) (lemma0 x)
#print axioms result0
end Case0
end Seed9
namespace Case9
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.join (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))) (.join (.interior (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B"))))))))) (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))), ("A", (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))))]
set_option maxHeartbeats 4200000 in
theorem result9 : conclusion.text = "(all A S (all B S (sub (int (join (int (cl (int (cl (int (cl (int B))))))) (cl (cl (int (cl (int (cl (int (cl A)))))))))) (join (int (int (cl (int (cl (int (cl (int B)))))))) (cl (cl (int (cl (int (cl (int (cl A))))))))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.interior (.join (.var "A") (.cl (.var "B")))) (.join (.interior (.var "A")) (.cl (.var "B"))))) (.atom (.sub (.interior (.join (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B")))))))) (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A"))))))))))) (.join (.interior (.interior (.cl (.interior (.cl (.interior (.cl (.interior (.var "B"))))))))) (.cl (.cl (.interior (.cl (.interior (.cl (.interior (.cl (.var "A")))))))))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed9.Case0.result0.2.2 s)
#print axioms result9
end Case9
namespace Seed10
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.meet (.var "A") (.var "B"))) (.meet (.var "A") (.interior (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (int (meet A B)) (meet A (int B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => ((v0 z) ∧ (v1 z)))
  let b1 : X → Prop := I s (fun z => (v1 z))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (v1 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∧ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (v0 ∧ v1)) → (b1 → v1) → (True ∧ b0) → v1 := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (v1 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (v0 ∧ v1)) → (b1 → v1) → ((True ∧ b0) → b1) → (b0 → (v0 ∧ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (v1 z)) x) (lemma0 x)
#print axioms result0
end Case0
end Seed10
namespace Case10
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.meet (.var "B") (.neg (.var "A")))) (.meet (.var "B") (.interior (.neg (.var "A"))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.neg (.var "A"))), ("A", (.var "B"))]
set_option maxHeartbeats 4200000 in
theorem result10 : conclusion.text = "(all A S (all B S (sub (int (meet B (neg A))) (meet B (int (neg A))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.interior (.meet (.var "A") (.var "B"))) (.meet (.var "A") (.interior (.var "B"))))) (.atom (.sub (.interior (.meet (.var "B") (.neg (.var "A")))) (.meet (.var "B") (.interior (.neg (.var "A")))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed10.Case0.result0.2.2 s)
#print axioms result10
end Case10
namespace Seed11
namespace Case0
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.meet (.var "A") (.var "B"))) (.meet (.var "A") (.interior (.var "B")))))))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
theorem result0 : conclusion.text = "(all A S (all B S (sub (int (meet A B)) (meet A (int B)))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, ?_⟩
  refine ⟨by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  unfold conclusion
  intro v0 d0 v1 d1
  simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox, openTest] at ⊢
  let b0 : X → Prop := I s (fun z => ((v0 z) ∧ (v1 z)))
  let b1 : X → Prop := I s (fun z => (v1 z))
  have lemma0 : ∀ x, (True ∧ (b0 x)) → b1 x := by
    apply MDA.Modal.lift s (U := fun x => (True ∧ (b0 x))) (A := fun z => (v1 z)) (s.inter _ _ s.total (interior s (fun z => ((v0 z) ∧ (v1 z)))))
    intro x hx
    have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (v0 ∧ v1)) → (b1 → v1) → (True ∧ b0) → v1 := by
      intro v0 v1 b0 b1
      intros
      first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
    exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (v1 z)) x) hx
  intro x
  have step : ∀ (v0 v1 b0 b1 : Prop), (b0 → (v0 ∧ v1)) → (b1 → v1) → ((True ∧ b0) → b1) → (b0 → (v0 ∧ b1)) := by
    intro v0 v1 b0 b1
    intros
    first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)
  exact step (v0 x) (v1 x) (b0 x) (b1 x) (iSub s (fun z => ((v0 z) ∧ (v1 z))) x) (iSub s (fun z => (v1 z)) x) (lemma0 x)
#print axioms result0
end Case0
end Seed11
namespace Case11
open MDA.ParallelSubst
def conclusion : Formula := (.univ "A" .S (.univ "B" .S (.atom (.sub (.interior (.meet (.cl (.interior (.var "B"))) (.neg (.interior (.cl (.var "A")))))) (.meet (.cl (.interior (.var "B"))) (.interior (.neg (.interior (.cl (.var "A"))))))))))
def mapping : MDA.ParallelSubst.Map := [("B", (.neg (.interior (.cl (.var "A"))))), ("A", (.cl (.interior (.var "B"))))]
set_option maxHeartbeats 4200000 in
theorem result11 : conclusion.text = "(all A S (all B S (sub (int (meet (cl (int B)) (neg (int (cl A))))) (meet (cl (int B)) (int (neg (int (cl A))))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by
  refine ⟨rfl, by decide, ?_⟩
  intro X s
  refine ⟨by decide, ?_⟩
  intro v0 _ v1 _
  exact MDA.ParallelSubst.reuse s mapping (.atom (.sub (.interior (.meet (.var "A") (.var "B"))) (.meet (.var "A") (.interior (.var "B"))))) (.atom (.sub (.interior (.meet (.cl (.interior (.var "B"))) (.neg (.interior (.cl (.var "A")))))) (.meet (.cl (.interior (.var "B"))) (.interior (.neg (.interior (.cl (.var "A")))))))) (extend (extend (initial X) "A" .S v0) "B" .S v1) (Γ := (MDA.Core.bind (MDA.Core.bind (fun _ => none) "A" (some .S)) "B" (some .S))) rfl (Seed11.Case0.result0.2.2 s)
#print axioms result11
end Case11
