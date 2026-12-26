import ParallelSubst

namespace MDA.Alpha
open Core General
universe u
variable {X : Type u} (s : MDA.Space X) (f : String → String)

def term : Term → Term
  | .var z => .var (f z)
  | .sing z => .sing (f z)
  | .unionF g => .unionF (f g)
  | .neg a => .neg (term a)
  | .interior a => .interior (term a)
  | .cl a => .cl (term a)
  | .meet a b => .meet (term a) (term b)
  | .join a b => .join (term a) (term b)

def pred : Atom → Atom
  | .eq x y => .eq (f x) (f y)
  | .mem y a => .mem (f y) (term f a)
  | .member a g => .member (term f a) (f g)
  | .sub a b => .sub (term f a) (term f b)
  | .same a b => .same (term f a) (term f b)
  | .disj a b => .disj (term f a) (term f b)
  | .opened a => .opened (term f a)
  | .closed a => .closed (term f a)

def formula : Formula → Formula
  | .atom a => .atom (pred f a)
  | .neg p => .neg (formula p)
  | .conj p q => .conj (formula p) (formula q)
  | .disj p q => .disj (formula p) (formula q)
  | .imp p q => .imp (formula p) (formula q)
  | .iff p q => .iff (formula p) (formula q)
  | .univ y d p => .univ (f y) d (formula p)
  | .exist y d p => .exist (f y) d (formula p)

def pull (e : Assignment X) : Assignment X :=
  ⟨fun z => e.point (f z), fun z => e.region (f z), fun z => e.family (f z)⟩

theorem terms (a : Term) (e : Assignment X) :
    denote s e (term f a) = denote s (pull f e) a := by
  induction a <;> simp_all [term,denote,pull]

theorem atoms (a : Atom) (e : Assignment X) :
    atom s e (pred f a) = atom s (pull f e) a := by
  cases a <;> simp only [pred,atom,terms] <;> rfl

def Faithful := ∀ x y, f x = f y ↔ x = y
variable (hf : Faithful f)
include hf

theorem extension (e : Assignment X) (x : String) (d : Dom) (v : Value X d) :
    pull f (extend e (f x) d v) = extend (pull f e) x d v := by
  unfold Faithful at hf
  cases d <;> simp [pull,extend] <;> funext z <;> simp [update,hf]

theorem formulas (p : Formula) (e : Assignment X) :
    holds s e (formula f p) = holds s (pull f e) p := by
  induction p generalizing e <;> simp_all only [formula,holds,atoms,extension f hf]

theorem scopeBind (Γ : Scope) (x : String) (d : Dom) :
    (fun z => Core.bind Γ (f x) (some d) (f z)) =
    Core.bind (fun z => Γ (f z)) x (some d) := by
  funext z
  unfold Faithful at hf
  simp [Core.bind,hf]

omit hf in
theorem termOk (Γ : Scope) (a : Term) :
    (term f a).ok Γ = a.ok (fun z => Γ (f z)) := by
  induction a <;> simp_all [term,Term.ok,isSet]

omit hf in
theorem atomOk (Γ : Scope) (a : Atom) :
    (pred f a).ok Γ = a.ok (fun z => Γ (f z)) := by
  cases a <;> simp [pred,Atom.ok,termOk]

theorem formulaOk (p : Formula) (Γ : Scope) :
    (formula f p).ok Γ = p.ok (fun z => Γ (f z)) := by
  induction p generalizing Γ <;> simp_all only [formula,Formula.ok,atomOk,scopeBind f hf]

theorem invariant (p : Formula) : satisfies s (formula f p) ↔ satisfies s p := by
  simp only [satisfies,formulaOk f hf,formulas s f hf]
  rfl

abbrev Keys := ParallelSubst.Map
def keys (σ : Keys) : Keys := σ.map fun (x,t) => (f x,t)

omit hf in
theorem closing (σ : Keys) (p : Formula) :
    formula f (ParallelSubst.close σ p) =
    ParallelSubst.close (keys f σ) (formula f p) := by
  induction σ generalizing p with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨x,t⟩ := pair
    exact ih (.univ x .S p)

theorem reuse (σ : Keys) (Γ : Scope) (p q : Formula) (e : Assignment X)
    (ok : ParallelSubst.checked (keys f σ) Γ (formula f p) = some q)
    (law : satisfies s (ParallelSubst.close σ p)) : holds s e q := by
  have renamed := (invariant s f hf _).mpr law
  rw [closing] at renamed
  exact ParallelSubst.reuse s _ _ _ e ok renamed

omit hf
def width : List String → Nat
  | [] => 0
  | x :: xs => max x.length (width xs)

def fresh (names : List String) (x : String) : String :=
  String.mk (List.replicate (width names + 1) 'Z') ++ x

theorem faithfulFresh (names : List String) : Faithful (fresh names) := by
  intro x y
  constructor
  · intro h
    have eq := congrArg String.toList h
    simp [fresh] at eq
    cases x; cases y; exact congrArg String.mk eq
  · exact congrArg _

theorem bound (names : List String) (x : String) (h : x ∈ names) :
    x.length ≤ width names := by
  induction names with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem outside (names : List String) (x : String) : fresh names x ∉ names := by
  intro h
  have le := bound _ _ h
  simp [fresh,String.length] at le
  omega

def auto (names : List String) (σ : Keys) (Γ : Scope) (p : Formula) :=
  ParallelSubst.checked (keys (fresh names) σ) Γ (formula (fresh names) p)

theorem autoReuse (names : List String) (σ : Keys) (Γ : Scope) (p q : Formula)
    (e : Assignment X) (ok : auto names σ Γ p = some q)
    (law : satisfies s (ParallelSubst.close σ p)) : holds s e q :=
  reuse s _ (faithfulFresh names) σ Γ p q e ok law

-- A target scope built from the same declarations cannot omit a reserved name.
def scope : List (String × Dom) → Scope
  | [] => fun _ => none
  | (x,d)::rest => Core.bind (scope rest) x (some d)

theorem reserved (ctx : List (String × Dom)) (z : String)
    (h : z ∉ ctx.map Prod.fst) : scope ctx z = none := by
  induction ctx with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨x,d⟩ := pair
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [scope,Core.bind,h.1,ih h.2]

theorem vacant (ctx : List (String × Dom)) (x : String) :
    scope ctx (fresh (ctx.map Prod.fst) x) = none :=
  reserved ctx _ (outside _ x)

def applyLaw (ctx : List (String × Dom)) (σ : Keys) (p : Formula) :=
  auto (ctx.map Prod.fst) σ (scope ctx) p

theorem sound (ctx : List (String × Dom)) (σ : Keys) (p q : Formula)
    (e : Assignment X) (ok : applyLaw ctx σ p = some q)
    (law : satisfies s (ParallelSubst.close σ p)) : holds s e q :=
  autoReuse s _ σ (scope ctx) p q e ok law

namespace Checks
def body : Formula := .exist "B" .S (.atom (.same (.var "A") (.var "B")))
def args : Keys := [("A", .var "B")]
def context : List (String × Dom) := [("B",.S)]
def result : Formula := .exist "ZZB" .S (.atom (.same (.var "B") (.var "ZZB")))

example : ParallelSubst.checked args (scope context) body = none := rfl
example : applyLaw context args body = some result := rfl
example : applyLaw [("B",.F)] args body = none := rfl
example : applyLaw [] args body = none := rfl
example : applyLaw context args (.exist "A" .S body) = none := rfl
example : applyLaw [("B",.S),("ZZB",.S)] args body =
    some (.exist "ZZZZB" .S (.atom (.same (.var "B") (.var "ZZZZB")))) := rfl

theorem source : satisfies s (ParallelSubst.close args body) := by
  refine ⟨rfl, ?_⟩
  intro U _
  exact ⟨U, trivial, fun _ => Iff.rfl⟩

theorem instanceProof (e : Assignment X) : holds s e result :=
  sound s context args body result e rfl (source s)

end Checks
#print axioms terms
#print axioms atoms
#print axioms extension
#print axioms formulas
#print axioms scopeBind
#print axioms termOk
#print axioms atomOk
#print axioms formulaOk
#print axioms invariant
#print axioms closing
#print axioms reuse
#print axioms faithfulFresh
#print axioms bound
#print axioms outside
#print axioms autoReuse
#print axioms reserved
#print axioms vacant
#print axioms sound
#print axioms Checks.source
#print axioms Checks.instanceProof
end MDA.Alpha
