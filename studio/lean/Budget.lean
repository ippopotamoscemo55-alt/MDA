import Transfer
namespace MDA.Budget
open MDA.Core

-- Visits to expression nodes, not wall time or Lean heartbeats.
inductive Program where
 | done (b : Bool)
 | pay (visits : Nat) (next : Program)
 | branch (test : Program) (next : Bool → Program)
open Program

def value : Program → Bool
 | .done b => b
 | .pay _ p => value p
 | .branch p k => value (k (value p))

def cost : Program → Nat
 | .done _ => 0
 | .pay n p => n + cost p
 | .branch p k => cost p + cost (k (value p))

def execute : Program → Nat → Option (Bool × Nat)
 | .done b, fuel => some (b,fuel)
 | .pay n p, fuel => if n ≤ fuel then execute p (fuel-n) else none
 | .branch p k, fuel => match execute p fuel with
   | none => none
   | some (b,left) => execute (k b) left

theorem exact_cost (p : Program) (fuel : Nat) :
    execute p fuel = if cost p ≤ fuel then some (value p, fuel-cost p) else none := by
 induction p generalizing fuel with
 | done => simp [execute,cost,value]
 | pay n p ih =>
   simp only [execute,cost,value,ih]
   by_cases h : n ≤ fuel
   · simp only [if_pos h, show cost p ≤ fuel - n ↔ n + cost p ≤ fuel by omega, Nat.sub_sub]
   · rw [if_neg h, if_neg (by omega)]
 | branch p k ih hk =>
   simp only [execute,cost,value,ih]
   by_cases h : cost p ≤ fuel
   · rw [if_pos h]
     simp only [hk]
     simp only [show cost (k (value p)) ≤ fuel - cost p ↔ cost p + cost (k (value p)) ≤ fuel by omega, Nat.sub_sub]
   · rw [if_neg h, if_neg (by omega)]

def nodes : Term → Nat
 | .var _ => 1
 | .sing _ | .unionF _ => 2
 | .neg a | .interior a | .cl a => 1 + nodes a
 | .meet a b | .join a b => 1 + nodes a + nodes b

def atomCost : Atom → Nat
 | .eq _ _ => 3
 | .mem _ a | .member a _ => 2 + nodes a
 | .sub a b | .disj a b | .same a b => 1 + nodes a + nodes b
 | .opened a | .closed a => 1 + nodes a

def scan (all : Bool) (body : Nat → Program) : List Nat → Program
 | [] => done all
 | v :: vs => branch (body v) fun b => if b == all then scan all body vs else done b

theorem all_spec (p : Nat → Program) (xs : List Nat) :
    value (scan true p xs) = xs.all (fun x => value (p x)) := by
 induction xs with
 | nil => rfl
 | cons x xs ih => cases h : value (p x) <;> simp [scan,value,h,ih]

theorem any_spec (p : Nat → Program) (xs : List Nat) :
    value (scan false p xs) = xs.any (fun x => value (p x)) := by
 induction xs with
 | nil => rfl
 | cons x xs ih => cases h : value (p x) <;> simp [scan,value,h,ih]

def compile (m : Core.Space) (e : Env) : Formula → Program
 | .atom a => pay (atomCost a) (done (a.run m e))
 | .neg a => pay 1 (branch (compile m e a) fun x => done (!x))
 | .conj a b => pay 1 (branch (compile m e a) fun x => if x then compile m e b else done false)
 | .disj a b => pay 1 (branch (compile m e a) fun x => if x then done true else compile m e b)
 | .imp a b => pay 1 (branch (compile m e a) fun x => if x then compile m e b else done true)
 | .iff a b => pay 1 (branch (compile m e a) fun x => branch (compile m e b) fun y => done (x == y))
 | .univ x d a => pay 1 (scan true (fun v => compile m (Core.bind e x v) a) (m.domain d))
 | .exist x d a => pay 1 (scan false (fun v => compile m (Core.bind e x v) a) (m.domain d))

theorem compile_correct (m : Core.Space) (e : Env) (f : Formula) :
    value (compile m e f) = f.run m e := by
 induction f generalizing e with
 | atom => rfl
 | neg a ha => simp [compile,value,Formula.run,ha]
 | conj a b ha hb | disj a b ha hb | imp a b ha hb =>
   cases h : a.run m e <;> simp [compile,value,Formula.run,ha,hb,h]
 | iff a b ha hb => simp [compile,value,Formula.run,ha,hb]
 | univ x d a ha => simp [compile,value,all_spec,Formula.run,ha]
 | exist x d a ha => simp [compile,value,any_spec,Formula.run,ha]

theorem sound (m : Core.Space) (h : m.valid = true) (f : Formula)
    (ok : f.ok (fun _ => none) = true) (fuel left : Nat) (b : Bool)
    (ran : execute (compile m (fun _ => 0) f) fuel = some (b,left)) :
    (b = true ↔ General.satisfies (Transfer.space m h) f) ∧
    left + cost (compile m (fun _ => 0) f) = fuel := by
 rw [exact_cost] at ran
 split at ran
 · simp only [Option.some.injEq,Prod.mk.injEq] at ran
   rw [← ran.1,compile_correct,← ran.2]
   exact ⟨Transfer.transfer h f ok,by omega⟩
 · contradiction

theorem exhausted (p : Program) (fuel : Nat) :
    execute p fuel = none ↔ fuel < cost p := by
 rw [exact_cost]
 split <;> simp_all <;> omega
#print axioms sound
#print axioms exhausted
end MDA.Budget
