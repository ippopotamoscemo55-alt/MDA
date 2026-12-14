-- Named finite first-order formulas vs a stack evaluator.
-- Predicate correctness is an explicit hypothesis, independent of domain size.
namespace MDA.Binding
inductive SortId where | point | set | opened | closed | family
abbrev Name := Nat
abbrev Env := Name → Nat
abbrev Domains := SortId → List Nat
inductive Formula where
  | atom (symbol : Nat) (args : List Name)
  | neg (p : Formula)
  | conj (p q : Formula)
  | disj (p q : Formula)
  | impl (p q : Formula)
  | equiv (p q : Formula)
  | univ (x : Name) (s : SortId) (p : Formula)
  | exist (x : Name) (s : SortId) (p : Formula)

def bind (e : Env) (x v : Nat) : Env := fun y => if y = x then v else e y
def lookup : List Name → List Nat → Name → Nat
  | x::xs, v::vs, y => if y = x then v else lookup xs vs y
  | _, _, _ => 0

def agrees (xs : List Name) (vs : List Nat) (e : Env) : Prop :=
  ∀ y, lookup xs vs y = e y

theorem extend {xs vs e} (h : agrees xs vs e) (x v : Nat) :
    agrees (x::xs) (v::vs) (bind e x v) := by
  intro y
  simp [lookup, bind, h y]

variable (D : Domains) (P : Nat → List Nat → Prop) (B : Nat → List Nat → Bool)
def holds (e : Env) : Formula → Prop
  | .atom a args => P a (args.map e)
  | .neg p => ¬ holds e p
  | .conj p q => holds e p ∧ holds e q
  | .disj p q => holds e p ∨ holds e q
  | .impl p q => holds e p → holds e q
  | .equiv p q => holds e p ↔ holds e q
  | .univ x s p => ∀ v ∈ D s, holds (bind e x v) p
  | .exist x s p => ∃ v ∈ D s, holds (bind e x v) p

def run (xs : List Name) (vs : List Nat) : Formula → Bool
  | .atom a args => B a (args.map (lookup xs vs))
  | .neg p => !run xs vs p
  | .conj p q => run xs vs p && run xs vs q
  | .disj p q => run xs vs p || run xs vs q
  | .impl p q => (!run xs vs p) || run xs vs q
  | .equiv p q => run xs vs p == run xs vs q
  | .univ x s p => (D s).all (fun v => run (x::xs) (v::vs) p)
  | .exist x s p => (D s).any (fun v => run (x::xs) (v::vs) p)

theorem correct (atoms : ∀ a args, B a args = true ↔ P a args)
    (f : Formula) (xs vs e) (h : agrees xs vs e) :
    run D B xs vs f = true ↔ holds D P e f := by
  induction f generalizing xs vs e with
  | atom a args =>
    have eq : lookup xs vs = e := funext h
    simp [run, holds, eq, atoms]
  | neg p ih =>
    rw [run, holds, ← ih xs vs e h]
    cases run D B xs vs p <;> decide
  | conj p q i j => simp [run, holds, i xs vs e h, j xs vs e h]
  | disj p q i j => simp [run, holds, i xs vs e h, j xs vs e h]
  | impl p q i j =>
    rw [run, holds, ← i xs vs e h, ← j xs vs e h]
    cases run D B xs vs p <;> cases run D B xs vs q <;> decide
  | equiv p q i j =>
    rw [run, holds, ← i xs vs e h, ← j xs vs e h]
    cases run D B xs vs p <;> cases run D B xs vs q <;> decide
  | univ x s p ih =>
    rw [run, holds, List.all_eq_true]
    exact forall_congr' fun v => forall_congr' fun _ => ih _ _ _ (extend h x v)
  | exist x s p ih =>
    rw [run, holds, List.any_eq_true]
    exact exists_congr fun v => and_congr_right fun _ => ih _ _ _ (extend h x v)

theorem initial (atoms : ∀ a args, B a args = true ↔ P a args) (f : Formula) :
    run D B [] [] f = true ↔ holds D P (fun _ => 0) f :=
  correct D P B atoms f [] [] _ (fun _ => rfl)

#print axioms extend
#print axioms correct
#print axioms initial
end MDA.Binding
