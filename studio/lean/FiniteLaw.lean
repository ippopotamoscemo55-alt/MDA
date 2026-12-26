import Filtration

/- Transfer MDA/1 syntax itself, rather than only a parallel modal language.
   Quantifier-free matrices may use all Boolean connectives. -/
namespace MDA.Filtration
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
variable {X : Type u}

def setTerm : Term → Prop
  | .var _ => True
  | .neg a | .interior a | .cl a => setTerm a
  | .meet a b | .join a b => setTerm a ∧ setTerm b
  | _ => False

def setAtom : Atom → Prop
  | .sub a b | .same a b | .disj a b => setTerm a ∧ setTerm b
  | .opened a | .closed a => setTerm a
  | _ => False

def matrix : Formula → Prop
  | .atom a => setAtom a
  | .neg a => matrix a
  | .conj a b | .disj a b | .imp a b | .iff a b => matrix a ∧ matrix b
  | _ => False

def termCost : Term → Nat
  | .var _ => 1
  | .neg a => termCost a
  | .interior a | .cl a => termCost a + 1
  | .meet a b | .join a b => termCost a + termCost b
  | _ => 0

def atomCost : Atom → Nat
  | .sub a b | .same a b | .disj a b => termCost a + termCost b
  | .opened a | .closed a => termCost a + 1
  | _ => 0

def cost : Formula → Nat
  | .atom a => atomCost a
  | .neg a => cost a
  | .conj a b | .disj a b | .imp a b | .iff a b => cost a + cost b
  | .univ _ _ a => cost a + 1
  | _ => 0

variable (s : Space X) (e : Assignment X)
def termTests : Term → List (Region X)
  | .var x => [e.region x]
  | .neg a => termTests a
  | .interior a => I s (denote s e a) :: termTests a
  | .cl a => I s (fun j => ¬ denote s e a j) :: termTests a
  | .meet a b | .join a b => termTests a ++ termTests b
  | _ => []

def atomTests : Atom → List (Region X)
  | .sub a b | .same a b | .disj a b => termTests s e a ++ termTests s e b
  | .opened a => denote s e a :: termTests s e a
  | .closed a => (fun j => ¬ denote s e a j) :: termTests s e a
  | _ => []

def tests : Formula → List (Region X)
  | .atom a => atomTests s e a
  | .neg a => tests a
  | .conj a b | .disj a b | .imp a b | .iff a b => tests a ++ tests b
  | _ => []

theorem termLength (a : Term) : (termTests s e a).length = termCost a := by
  induction a <;> simp_all [termTests,termCost]

theorem atomLength (a : Atom) : (atomTests s e a).length = atomCost a := by
  cases a <;> simp [atomTests,atomCost,termLength]

theorem matrixLength (a : Formula) (h : matrix a) : (tests s e a).length = cost a := by
  induction a <;> simp_all [matrix,tests,cost,atomLength]

variable (ts : List (Region X))
noncomputable def push (env : Assignment X) : Assignment (Cell ts) :=
  {initial _ with region := fun k a => env.region k (rep ts a)}

theorem allCells {p : X → Prop} {q : Cell ts → Prop} (h : Matches ts p q) :
    (∀ a, q a) ↔ (∀ x, p x) := by
  constructor
  · exact fun g x => (h x).mp (g _)
  · intro g a
    rw [← sectionRep ts a]
    exact (h _).mpr (g _)

theorem termTransfer (a : Term) (pure : setTerm a) (incl : termTests s e a ⊆ ts) :
    Matches ts (denote s e a) (denote (frame ts s).space (push ts e) a) := by
  induction a with
  | var x =>
    exact fun y => agree ts y (e.region x) (incl (by simp [termTests]))
  | neg a ih =>
    exact fun x => not_congr (ih pure incl x)
  | interior a ih =>
    simp only [termTests, List.cons_subset] at incl
    exact box ts s (ih pure incl.2) incl.1
  | cl a ih =>
    simp only [termTests, List.cons_subset] at incl
    have h := ih pure incl.2
    have g := box ts s (q := fun j => ¬ denote (frame ts s).space (push ts e) a j)
      (fun x => not_congr (h x)) incl.1
    rw [dK, dK, dualBox, dualBox]
    exact fun x => not_congr (g x)
  | meet a b ih ig =>
    simp only [termTests, List.append_subset] at incl
    exact fun x => and_congr (ih pure.1 incl.1 x) (ig pure.2 incl.2 x)
  | join a b ih ig =>
    simp only [termTests, List.append_subset] at incl
    exact fun x => or_congr (ih pure.1 incl.1 x) (ig pure.2 incl.2 x)
  | _ => simp [setTerm] at pure

theorem atomTransfer (a : Atom) (pure : setAtom a) (incl : atomTests s e a ⊆ ts) :
    atom (frame ts s).space (push ts e) a ↔ atom s e a := by
  cases a <;> simp only [setAtom,atomTests, List.cons_subset, List.append_subset] at pure incl
  case sub a b =>
    apply allCells ts
    exact fun x => imp_congr (termTransfer s e ts a pure.1 incl.1 x)
      (termTransfer s e ts b pure.2 incl.2 x)
  case same a b =>
    apply allCells ts
    exact fun x => iff_congr (termTransfer s e ts a pure.1 incl.1 x)
      (termTransfer s e ts b pure.2 incl.2 x)
  case disj a b =>
    apply allCells ts
    exact fun x => not_congr (and_congr (termTransfer s e ts a pure.1 incl.1 x)
      (termTransfer s e ts b pure.2 incl.2 x))
  case opened a => exact openTransfer ts s (termTransfer s e ts a pure incl.2) incl.1
  case closed a =>
    exact openTransfer ts s (fun x => not_congr (termTransfer s e ts a pure incl.2 x)) incl.1
  all_goals contradiction

theorem matrixTransfer (a : Formula) (pure : matrix a) (incl : tests s e a ⊆ ts) :
    holds (frame ts s).space (push ts e) a ↔ holds s e a := by
  induction a with
  | atom a => exact atomTransfer s e ts a pure incl
  | neg a ih => exact not_congr (ih pure incl)
  | conj a b ih ig =>
    simp only [tests, List.append_subset] at incl
    exact and_congr (ih pure.1 incl.1) (ig pure.2 incl.2)
  | disj a b ih ig =>
    simp only [tests, List.append_subset] at incl
    exact or_congr (ih pure.1 incl.1) (ig pure.2 incl.2)
  | imp a b ih ig =>
    simp only [tests, List.append_subset] at incl
    exact imp_congr (ih pure.1 incl.1) (ig pure.2 incl.2)
  | iff a b ih ig =>
    simp only [tests, List.append_subset] at incl
    exact iff_congr (ih pure.1 incl.1) (ig pure.2 incl.2)
  | _ => simp [matrix] at pure

#print axioms termLength
#print axioms atomLength
#print axioms matrixLength
#print axioms allCells
#print axioms termTransfer
#print axioms atomTransfer
#print axioms matrixTransfer
end MDA.Filtration

namespace MDA.Filtration
open MDA.Core MDA.General MDA.Modal
universe u
variable {X : Type u} (s : Space X)

-- A universal set prefix of arbitrary length, followed by any Boolean
-- combination of the supported set atoms. No claim about alternating binders.
def fragment : Formula → Prop
  | .univ _ d a => (d = .S ∨ d = .O ∨ d = .C) ∧ fragment a
  | f => matrix f

theorem pushBinder (ts : List (Region X)) (e : Assignment X) (x : String)
    (A : Region X) :
    push ts (extend e x .S A) = extend (push ts e) x .S (fun a => A (rep ts a)) := by
  simp only [push, extend, Assignment.mk.injEq]
  simp only [true_and, and_true]
  funext k a
  by_cases h : k = x <;> simp [update,h]

theorem matrixFail (e : Assignment X) (f : Formula) (h : matrix f)
    (bad : ¬ holds s e f) :
    ∃ obs : List (Region X), obs.length = cost f ∧
      ∀ ts, obs ⊆ ts → ¬ holds (frame ts s).space (push ts e) f :=
  ⟨tests s e f, matrixLength s e f h, fun ts sub v => bad ((matrixTransfer s e ts f h sub).mp v)⟩

theorem prefixFail (f : Formula) (e : Assignment X) (h : fragment f)
    (bad : ¬ holds s e f) :
    ∃ obs : List (Region X), obs.length = cost f ∧
      ∀ ts, obs ⊆ ts → ¬ holds (frame ts s).space (push ts e) f := by
  induction f generalizing e with
  | univ x d a ih =>
    rw [fragment] at h
    rw [holds] at bad
    obtain ⟨A,ha⟩ := Classical.not_forall.mp bad
    have hh := Classical.not_imp.mp ha
    obtain ⟨obs,len,ind⟩ := ih (extend e x d A) h.2 hh.2
    rcases h.1 with rfl | rfl | rfl
    · refine ⟨A :: obs, by simp [cost,len], ?_⟩
      intro ts sub valid
      apply ind ts (List.cons_subset.mp sub).2
      rw [pushBinder]
      exact valid _ trivial
    · refine ⟨A :: obs, by simp [cost,len], ?_⟩
      intro ts sub valid
      have inc := List.cons_subset.mp sub
      have ho : (frame ts s).space.opens (fun a => A (rep ts a)) :=
        (openTransfer ts s (p := A) (fun y => agree ts y A inc.1) inc.1).mpr hh.1
      apply ind ts inc.2
      rw [show push ts (extend e x .O A) = extend (push ts e) x .O (fun a => A (rep ts a))
        from pushBinder ts e x A]
      exact valid _ ho
    · let P : Region X := fun y => ¬ A y
      refine ⟨P :: obs, by simp [cost,len], ?_⟩
      intro ts sub valid
      have inc := List.cons_subset.mp sub
      have hc : (frame ts s).space.opens (fun a => P (rep ts a)) :=
        (openTransfer ts s (p := P) (fun y => agree ts y P inc.1) inc.1).mpr hh.1
      apply ind ts inc.2
      rw [show push ts (extend e x .C A) = extend (push ts e) x .C (fun a => A (rep ts a))
        from pushBinder ts e x A]
      exact valid _ hc
  | _ => exact matrixFail s e _ h bad

def Small (Y : Type) (n : Nat) : Prop :=
  ∃ (l : List (List Bool)) (f : Y → List Bool),
    l.length = 2^n ∧ (∀ a, f a ∈ l) ∧ (∀ a b, f a = f b → a = b)

theorem finiteCountermodel (f : Formula) (h : fragment f)
    (bad : ¬ satisfies s f) :
    ∃ (Y : Type) (g : Frame Y), Small Y (cost f) ∧ ¬ satisfies g.space f := by
  by_cases ok : f.ok (fun _ => none) = true
  · obtain ⟨obs,len,fail⟩ := prefixFail s f (initial X) h (fun v => bad ⟨ok,v⟩)
    refine ⟨Cell obs,frame obs s,?_,fun v => fail obs (fun _ hp => hp) v.2⟩
    rw [← len]
    exact finiteCells obs
  · let obs : List (Region X) := List.replicate (cost f) (fun _ => False)
    have len : obs.length = cost f := by simp [obs]
    refine ⟨Cell obs,frame obs s,?_,fun v => ok v.1⟩
    rw [← len]
    exact finiteCells obs

theorem liftValidity (f : Formula) (h : fragment f)
    (valid : ∀ (Y : Type) (g : Frame Y), Small Y (cost f) → satisfies g.space f) :
    satisfies s f := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨Y,g,b,neg⟩ := finiteCountermodel s f h bad
  exact neg (valid Y g b)

#print axioms pushBinder
#print axioms matrixFail
#print axioms prefixFail
#print axioms finiteCountermodel
#print axioms liftValidity
end MDA.Filtration
