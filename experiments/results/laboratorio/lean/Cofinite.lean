namespace MDA.Cofinite

abbrev Region := Nat → Prop
def IsOpen (U : Region) : Prop :=
  (∀ n, ¬ U n) ∨ ∃ k, ∀ n, k ≤ n → U n

theorem empty : IsOpen (fun _ => False) := Or.inl (fun _ h => h)
theorem whole : IsOpen (fun _ => True) := Or.inr ⟨0, fun _ _ => trivial⟩

theorem inter {U V : Region} (u : IsOpen U) (v : IsOpen V) :
    IsOpen (fun n => U n ∧ V n) := by
  rcases u with h | ⟨k,h⟩
  · exact Or.inl fun n p => h n p.1
  rcases v with g | ⟨l,g⟩
  · exact Or.inl fun n p => g n p.2
  exact Or.inr ⟨max k l, fun n hn => ⟨h n (by omega),g n (by omega)⟩⟩

theorem unions (B : Region → Prop) (h : ∀ U, B U → IsOpen U) :
    IsOpen (fun n => ∃ U, B U ∧ U n) := by
  by_cases e : ∃ U, B U ∧ ∃ x, U x
  · obtain ⟨U,b,x,p⟩ := e
    rcases h U b with g | ⟨k,g⟩
    · exact False.elim (g x p)
    exact Or.inr ⟨k, fun n hn => ⟨U,b,g n hn⟩⟩
  · left
    rintro n ⟨U,b,p⟩
    exact e ⟨U,b,n,p⟩

theorem closedSingle (x : Nat) : IsOpen (fun n => ¬ n = x) :=
  Or.inr ⟨x+1, fun n hn => by omega⟩

theorem notOpenSingle (x : Nat) : ¬ IsOpen (fun n => n = x) := by
  rintro (h | ⟨k,h⟩)
  · exact h x rfl
  · have := h (k+x+1) (by omega)
    change k+x+1 = x at this
    omega

def T2 : Prop := ∀ x y : Nat, ∃ U V : Region, IsOpen U ∧ IsOpen V ∧
  (x ≠ y → U x ∧ V y ∧ ∀ n, ¬ (U n ∧ V n))

theorem notT2 : ¬ T2 := by
  intro h
  obtain ⟨U,V,u,v,p⟩ := h 0 1
  obtain ⟨a,b,d⟩ := p (by decide)
  rcases u with e | ⟨k,g⟩
  · exact e 0 a
  rcases v with e | ⟨l,f⟩
  · exact e 1 b
  exact d (max k l) ⟨g _ (by omega), f _ (by omega)⟩

inductive Formula where
  | hausdorff | closedSingles | openSingles | discrete
  | neg (a : Formula)
  | conj (a b : Formula)
  | disj (a b : Formula)
  | imp (a b : Formula)

def holds : Formula → Prop
  | .hausdorff => T2
  | .closedSingles => ∀ x, IsOpen (fun n => ¬ n = x)
  | .openSingles => ∀ x, IsOpen (fun n => n = x)
  | .discrete => ∀ U, IsOpen U
  | .neg a => ¬ holds a
  | .conj a b => holds a ∧ holds b
  | .disj a b => holds a ∨ holds b
  | .imp a b => holds a → holds b

def eval : Formula → Bool
  | .closedSingles => true
  | .hausdorff | .openSingles | .discrete => false
  | .neg a => !eval a
  | .conj a b => eval a && eval b
  | .disj a b => eval a || eval b
  | .imp a b => !eval a || eval b

theorem correct (f : Formula) : eval f = true ↔ holds f := by
  induction f with
  | hausdorff => exact ⟨by simp [eval], fun h => False.elim (notT2 h)⟩
  | closedSingles => exact ⟨fun _ => closedSingle, fun _ => rfl⟩
  | openSingles => exact ⟨by simp [eval], fun h => False.elim (notOpenSingle 0 (h 0))⟩
  | discrete => exact ⟨by simp [eval], fun h => False.elim (notOpenSingle 0 (h _))⟩
  | neg a ha => simp [eval, holds, ← ha]
  | conj a b ha hb => simp [eval, holds, ← ha, ← hb]
  | disj a b ha hb => simp [eval, holds, ← ha, ← hb]
  | imp a b ha hb =>
    simp only [eval, holds, ← ha]
    rw [← hb]
    cases eval a <;> simp

theorem separates (a b : Formula) (h : eval a = true) (g : eval b = false) :
    holds a ∧ ¬ holds b :=
  ⟨(correct a).mp h, fun p => by have := (correct b).mpr p; simp [g] at this⟩

#print axioms inter
#print axioms unions
#print axioms correct
#print axioms separates
end MDA.Cofinite

namespace MDA.Cofinite
-- Independent serialization. A certificate must also reproduce both MDA inputs.
def render : Formula → String
  | .closedSingles => "(all x X (closed (sing x)))"
  | .openSingles => "(all x X (open (sing x)))"
  | .discrete => "(all A S (open A))"
  | .hausdorff => "(all x X (all y X (ex U O (ex V O (imp (not (eq x y)) (and (in x U) (and (in y V) (disj U V))))))))"
  | .neg a => "(not " ++ render a ++ ")"
  | .conj a b => "(and " ++ render a ++ " " ++ render b ++ ")"
  | .disj a b => "(or " ++ render a ++ " " ++ render b ++ ")"
  | .imp a b => "(imp " ++ render a ++ " " ++ render b ++ ")"

def Refuted (s t : String) : Prop :=
  ∃ a b, render a = s ∧ render b = t ∧ holds a ∧ ¬ holds b
end MDA.Cofinite
