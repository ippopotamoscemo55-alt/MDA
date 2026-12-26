import Reindex
import Transfer
import Projection
import Modal
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
namespace Case0
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result0 : conclusion.text = "(imp (all A S (all B S (imp (disj A (cl B)) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj A B) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (disj A (cl B)) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (disj A B) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result0
end Case0
namespace Case1
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result1 : conclusion.text = "(imp (all A S (all B S (imp (disj (cl A) B) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj A B) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (disj (cl A) B) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (disj A B) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result1
end Case1
namespace Case2
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 1, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result2 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj A B) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (disj A B) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result2
end Case2
namespace Case3
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 1, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result3 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj A (cl B)) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (disj A (cl B)) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result3
end Case3
namespace Case4
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 1, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result4 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj (cl A) B) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (disj (cl A) B) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result4
end Case4
namespace Case5
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.atom (.opened (.var "A")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 1, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.atom (.opened (.var "A")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result5 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))) (all A S (all B S (imp (and (disj A B) (open A)) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (and (disj A B) (open A)) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result5
end Case5
namespace Case6
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.atom (.opened (.var "A")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.atom (.opened (.var "A")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result6 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A B) (open A)) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj A B) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (and (disj A B) (open A)) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (disj A B) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result6
end Case6
namespace Case7
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 1, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result7 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj A B) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (disj A B) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result7
end Case7
namespace Case8
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 1, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result8 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj A (cl B)) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (disj A (cl B)) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result8
end Case8
namespace Case9
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 1, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.atom (.disj (.cl (.var "A")) (.var "B"))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result9 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B))))) (all A S (all B S (imp (disj (cl A) B) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (disj (cl A) B) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result9
end Case9
namespace Case10
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨4, [0, 1, 3, 5, 7, 15]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.cl (.var "B")))) (.atom (.disj (.cl (.var "A")) (.var "B")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result10 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B))))) (all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (and (disj A (cl B)) (disj (cl A) B)) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result10
end Case10
namespace Case11
def conclusion : Formula := (.imp (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))) (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.atom (.opened (.var "A")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B"))))))))
def model : MDA.Core.Space := ⟨2, [0, 1, 3]⟩
def l : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.conj (.atom (.opened (.var "A"))) (.atom (.opened (.var "B"))))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
def r : Formula := (.univ "A" .S (.univ "B" .S (.imp (.conj (.atom (.disj (.var "A") (.var "B"))) (.atom (.opened (.var "A")))) (.atom (.disj (.cl (.var "A")) (.cl (.var "B")))))))
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem result11 : conclusion.text = "(imp (all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B))))) (all A S (all B S (imp (and (disj A B) (open A)) (disj (cl A) (cl B))))))" ∧
    conclusion.ok (fun _ => none) = true ∧
    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by
  refine ⟨rfl, by decide, ?_⟩
  have cert : Refuted model l r "(all A S (all B S (imp (and (disj A B) (and (open A) (open B))) (disj (cl A) (cl B)))))" "(all A S (all B S (imp (and (disj A B) (open A)) (disj (cl A) (cl B)))))" :=
    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert
  intro h
  exact hr ⟨by decide, (h _ s).2 hl.2⟩
#print axioms result11
end Case11
