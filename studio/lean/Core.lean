-- MDA/1. Set expressions, predicates and binders have distinct constructors.
namespace MDA.Core
inductive Dom where | X | S | O | C | F deriving DecidableEq
inductive Term where
 | var (x : String)
 | sing (x : String)
 | unionF (f : String)
 | neg (a : Term)
 | interior (a : Term)
 | cl (a : Term)
 | meet (a b : Term)
 | join (a b : Term)
inductive Atom where
 | eq (x y : String)
 | mem (x : String) (s : Term)
 | member (s : Term) (f : String)
 | sub (a b : Term)
 | disj (a b : Term)
 | same (a b : Term)
 | opened (a : Term)
 | closed (a : Term)
inductive Formula where
 | atom (a : Atom)
 | neg (a : Formula)
 | conj (a b : Formula)
 | disj (a b : Formula)
 | imp (a b : Formula)
 | iff (a b : Formula)
 | univ (x : String) (d : Dom) (a : Formula)
 | exist (x : String) (d : Dom) (a : Formula)

def Dom.text : Dom → String
 | .X => "X" | .S => "S" | .O => "O" | .C => "C" | .F => "F"
def unary (op a : String) := "(" ++ op ++ " " ++ a ++ ")"
def binary (op a b : String) := unary op (a ++ " " ++ b)
def Term.text : Term → String
 | .var x => x
 | .sing x => unary "sing" x
 | .unionF f => unary "@union" f
 | .neg a => unary "neg" a.text
 | .interior a => unary "int" a.text
 | .cl a => unary "cl" a.text
 | .meet a b => binary "meet" a.text b.text
 | .join a b => binary "join" a.text b.text
def Atom.text : Atom → String
 | .eq x y => binary "eq" x y
 | .mem x s => binary "in" x s.text
 | .member s f => binary "@member" s.text f
 | .sub a b => binary "sub" a.text b.text
 | .disj a b => binary "disj" a.text b.text
 | .same a b => binary "same" a.text b.text
 | .opened a => unary "open" a.text
 | .closed a => unary "closed" a.text
def Formula.text : Formula → String
 | .atom a => a.text
 | .neg a => unary "not" a.text
 | .conj a b => binary "and" a.text b.text
 | .disj a b => binary "or" a.text b.text
 | .imp a b => binary "imp" a.text b.text
 | .iff a b => binary "iff" a.text b.text
 | .univ x d a => binary ("all " ++ x) d.text a.text
 | .exist x d a => binary ("ex " ++ x) d.text a.text

abbrev Scope := String → Option Dom
def isSet (s : Scope) (x : String) := s x == some .S || s x == some .O || s x == some .C
def Term.ok (s : Scope) : Term → Bool
 | .var x => isSet s x
 | .sing x => s x == some .X
 | .unionF f => s f == some .F
 | .neg a | .interior a | .cl a => a.ok s
 | .meet a b | .join a b => a.ok s && b.ok s
def Atom.ok (s : Scope) : Atom → Bool
 | .eq x y => s x == some .X && s y == some .X
 | .mem x a => s x == some .X && a.ok s
 | .member a f => a.ok s && s f == some .F
 | .sub a b | .disj a b | .same a b => a.ok s && b.ok s
 | .opened a | .closed a => a.ok s
def bind {α : Type} (e : String → α) (x : String) (v : α) := fun y => if y = x then v else e y
def Formula.ok (s : Scope) : Formula → Bool
 | .atom a => a.ok s
 | .neg a => a.ok s
 | .conj a b | .disj a b | .imp a b | .iff a b => a.ok s && b.ok s
 | .univ x d a | .exist x d a => (s x).isNone && a.ok (bind s x (some d))

structure Space where
 n : Nat
 opens : List Nat
def Space.full (m : Space) := 2^m.n - 1
def Space.compl (m : Space) (s : Nat) := m.full ^^^ s
def Space.domain (m : Space) : Dom → List Nat
 | .X => List.range m.n
 | .S => List.range (2^m.n)
 | .O => m.opens
 | .C => m.opens.map m.compl
 | .F => List.range (2^(2^m.n))
def Space.inside (m : Space) (s : Nat) :=
 m.opens.foldl (fun u b => if b &&& s == b then u ||| b else u) 0

abbrev Env := String → Nat
variable (m : Space) (e : Env)
def Term.val (m : Space) (e : Env) : Term → Nat
 | .var x => e x
 | .sing x => 1 <<< e x
 | .unionF f => (m.domain .S).foldl (fun u b => if (e f).testBit b then u ||| b else u) 0
 | .neg a => m.compl (a.val m e)
 | .interior a => m.inside (a.val m e)
 | .cl a => m.compl (m.inside (m.compl (a.val m e)))
 | .meet a b => a.val m e &&& b.val m e
 | .join a b => a.val m e ||| b.val m e

def Atom.run : Atom → Bool
 | .eq x y => e x == e y
 | .mem x a => (a.val m e).testBit (e x)
 | .member a f => (e f).testBit (a.val m e)
 | .sub a b => (a.val m e &&& b.val m e) == a.val m e
 | .disj a b => (a.val m e &&& b.val m e) == 0
 | .same a b => a.val m e == b.val m e
 | .opened a => m.opens.contains (a.val m e)
 | .closed a => (m.domain .C).contains (a.val m e)

def Atom.holds : Atom → Prop
 | .eq x y => e x = e y
 | .mem x a => (a.val m e).testBit (e x) = true
 | .member a f => (e f).testBit (a.val m e) = true
 | .sub a b => ∀ i, (a.val m e).testBit i = true → (b.val m e).testBit i = true
 | .disj a b => ∀ i, ¬ ((a.val m e).testBit i = true ∧ (b.val m e).testBit i = true)
 | .same a b => ∀ i, (a.val m e).testBit i = (b.val m e).testBit i
 | .opened a => a.val m e ∈ m.opens
 | .closed a => a.val m e ∈ m.domain .C

theorem bitEq (a b : Nat) : a = b ↔ ∀ i, a.testBit i = b.testBit i :=
 ⟨fun h i => by rw [h], Nat.eq_of_testBit_eq⟩
theorem Atom.correct (a : Atom) : a.run m e = true ↔ a.holds m e := by
 cases a <;> simp [Atom.run, Atom.holds, List.contains_iff_mem]
 all_goals
  rw [bitEq]
 all_goals
  apply forall_congr'
  intro i
  rename_i a b
  simp [Nat.testBit_and]
  <;> cases (a.val m e).testBit i <;> cases (b.val m e).testBit i <;> decide

def Formula.run (m : Space) (e : Env) : Formula → Bool
 | .atom a => a.run m e
 | .neg a => !a.run m e
 | .conj a b => a.run m e && b.run m e
 | .disj a b => a.run m e || b.run m e
 | .imp a b => !a.run m e || b.run m e
 | .iff a b => a.run m e == b.run m e
 | .univ x d a => (m.domain d).all fun v => a.run m (bind e x v)
 | .exist x d a => (m.domain d).any fun v => a.run m (bind e x v)

def Formula.holds (m : Space) (e : Env) : Formula → Prop
 | .atom a => a.holds m e
 | .neg a => ¬ a.holds m e
 | .conj a b => a.holds m e ∧ b.holds m e
 | .disj a b => a.holds m e ∨ b.holds m e
 | .imp a b => a.holds m e → b.holds m e
 | .iff a b => a.holds m e ↔ b.holds m e
 | .univ x d a => ∀ v ∈ m.domain d, a.holds m (bind e x v)
 | .exist x d a => ∃ v ∈ m.domain d, a.holds m (bind e x v)

theorem correct (f : Formula) : f.run m e = true ↔ f.holds m e := by
 induction f generalizing e with
 | atom a => exact a.correct m e
 | neg a ha => simp [Formula.run, Formula.holds, ← ha]
 | conj a b ha hb => simp [Formula.run, Formula.holds, ← ha, ← hb]
 | disj a b ha hb => simp [Formula.run, Formula.holds, ← ha, ← hb]
 | imp a b ha hb =>
   simp only [Formula.run, Formula.holds, ← ha, ← hb]
   cases a.run m e <;> simp
 | iff a b ha hb =>
   simp only [Formula.run, Formula.holds, ← ha, ← hb]
   cases a.run m e <;> cases b.run m e <;> simp
 | univ x d a ha => simp [Formula.run, Formula.holds, ha]
 | exist x d a ha => simp [Formula.run, Formula.holds, ha]
#print axioms correct
end MDA.Core

namespace MDA.Core
def Space.valid (s : Space) : Bool :=
 s.opens.contains 0 && s.opens.contains s.full &&
 s.opens.all (fun a => decide (a ≤ s.full) && s.opens.all
   (fun b => s.opens.contains (a &&& b) && s.opens.contains (a ||| b)))

def Refuted (s : Space) (a b : Formula) (left right : String) : Prop :=
 s.valid = true ∧
   a.ok (fun _ => none) = true ∧ b.ok (fun _ => none) = true ∧
   a.text = left ∧ b.text = right ∧
   a.holds s (fun _ => 0) ∧ ¬ b.holds s (fun _ => 0)

theorem refute (s : Space) (a b : Formula) (left right : String)
    (h : s.valid = true) (u : a.ok (fun _ => none) = true)
    (v : b.ok (fun _ => none) = true) (p : a.text = left) (q : b.text = right)
    (ha : a.run s (fun _ => 0) = true) (hb : b.run s (fun _ => 0) = false) :
    Refuted s a b left right :=
  ⟨h,u,v,p,q,(correct s _ a).mp ha,fun r => by
    have := (correct s _ b).mpr r
    simp [hb] at this⟩
#print axioms refute
end MDA.Core
