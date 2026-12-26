import Substitution

namespace MDA.ParallelSubst
open Core General
universe u
variable {X : Type u} (s : MDA.Space X)
abbrev Map := List (String × Term)
def lookup (z : String) : Map → Term
  | [] => .var z
  | (x,t)::rest => if z = x then t else lookup z rest

variable (σ : Map)
def term : Term → Term
  | .var z => lookup z σ
  | .sing z => .sing z
  | .unionF f => .unionF f
  | .neg a => .neg (term a)
  | .interior a => .interior (term a)
  | .cl a => .cl (term a)
  | .meet a b => .meet (term a) (term b)
  | .join a b => .join (term a) (term b)

def pred : Atom → Atom
  | .eq x y => .eq x y
  | .mem y a => .mem y (term σ a)
  | .member a f => .member (term σ a) f
  | .sub a b => .sub (term σ a) (term σ b)
  | .same a b => .same (term σ a) (term σ b)
  | .disj a b => .disj (term σ a) (term σ b)
  | .opened a => .opened (term σ a)
  | .closed a => .closed (term σ a)

def formula : Formula → Formula
  | .atom a => .atom (pred σ a)
  | .neg p => .neg (formula p)
  | .conj p q => .conj (formula p) (formula q)
  | .disj p q => .disj (formula p) (formula q)
  | .imp p q => .imp (formula p) (formula q)
  | .iff p q => .iff (formula p) (formula q)
  | .univ y d p => .univ y d (formula p)
  | .exist y d p => .exist y d (formula p)

def env (e : Assignment X) : Assignment X :=
  {e with region := fun z => denote s e (lookup z σ)}

theorem terms (a : Term) (e : Assignment X) :
    denote s e (term σ a) = denote s (env s σ e) a := by
  induction a <;> simp_all [term,denote,env]

theorem atoms (a : Atom) (e : Assignment X) :
    atom s e (pred σ a) = atom s (env s σ e) a := by
  cases a <;> simp only [pred,atom,terms] <;> rfl

def fits (Γ : Scope) := σ.all fun p => p.2.ok Γ
def avoids (y : String) := σ.all fun p => p.1 != y
def safe (Γ : Scope) : Formula → Bool
  | .atom _ => true
  | .neg a => safe Γ a
  | .conj a b | .disj a b | .imp a b | .iff a b => safe Γ a && safe Γ b
  | .univ y d p | .exist y d p =>
    (Γ y).isNone && avoids σ y && safe (Core.bind Γ y (some d)) p

variable {Γ : Scope} {y : String} {d : Dom}
theorem consEnv (x : String) (t : Term) (a : Assignment X) : env s ((x,t)::σ) a =
    extend (env s σ a) x .S (denote s a t) := by
  simp [env,lookup,extend]
  funext z
  simp only [update]
  split <;> rfl

theorem commute (e : Assignment X) (v : Value X d) (h : fits σ Γ)
    (hy : Γ y = none) (hn : avoids σ y) :
    env s σ (extend e y d v) = extend (env s σ e) y d v := by
  induction σ with
  | nil =>
    have id' (a : Assignment X) : env s [] a = a := by
      simp [env,lookup,denote]
    rw [id',id']
  | cons p rest ih =>
    obtain ⟨x,t⟩ := p
    simp only [fits,avoids,List.all_cons,Bool.and_eq_true,bne_iff_ne] at h hn
    rw [consEnv,consEnv,(Substitution.fresh s t h.1 hy e v).2,ih h.2 hn.2]
    cases d <;> simp only [extend,Substitution.swap x _ (Ne.symm hn.1)]

theorem weaken (h : fits σ Γ) (hy : Γ y = none) (d : Dom) :
    fits σ (Core.bind Γ y (some d)) := by
  simp only [fits,List.all_eq_true] at *
  exact fun p hp => Substitution.weaken _ (h p hp) hy d

theorem formulas (p : Formula) (e : Assignment X) (h : fits σ Γ) (hp : safe σ Γ p) :
    holds s e (formula σ p) = holds s (env s σ e) p := by
  induction p generalizing Γ e with
  | atom a => exact atoms s σ a e
  | neg a ih => simp only [formula,holds,ih e h hp]
  | conj a b ih jh | disj a b ih jh | imp a b ih jh | iff a b ih jh =>
    simp only [safe,Bool.and_eq_true] at hp
    simp only [formula,holds,ih e h hp.1,jh e h hp.2]
  | univ z k a ih | exist z k a ih =>
    simp only [safe,Bool.and_eq_true,Option.isNone_iff_eq_none] at hp
    have step (v : Value X k) := ih (extend e z k v) (weaken σ h hp.1.1 k) hp.2
    simp only [formula,holds,step,commute s σ _ _ h hp.1.1 hp.1.2]

-- The innermost binder is first. All terms refer to the original assignment.
def close : Map → Formula → Formula
  | [],p => p
  | (x,_)::rest,p => close rest (.univ x .S p)

theorem specialize (p : Formula) (e : Assignment X) (law : holds s e (close σ p)) :
    holds s (env s σ e) p := by
  induction σ generalizing p with
  | nil =>
    have id' : env s [] e = e := by simp [env,lookup,denote]
    rw [id']; exact law
  | cons pair rest ih =>
    obtain ⟨x,t⟩ := pair
    rw [consEnv]
    exact ih (.univ x .S p) law (denote s e t) trivial

def checked (Γ : Scope) (p : Formula) : Option Formula :=
  if (close σ p).ok (fun _ => none) && fits σ Γ && safe σ Γ p && (formula σ p).ok Γ
  then some (formula σ p) else none

theorem instantiate (p q : Formula) (e : Assignment X)
    (ok : checked σ Γ p = some q) (law : holds s e (close σ p)) :
    q.ok Γ ∧ holds s e q := by
  unfold checked at ok
  split at ok
  · rename_i h
    cases ok
    simp only [Bool.and_eq_true] at h
    exact ⟨h.2,(formulas s σ p e h.1.1.2 h.1.2).symm ▸ specialize s σ p e law⟩
  · contradiction

#print axioms terms
#print axioms atoms
#print axioms consEnv
#print axioms commute
#print axioms weaken
#print axioms formulas
#print axioms specialize
#print axioms instantiate

-- A closed premise can be imported in any ambient assignment.
structure Agree (Γ : Scope) (a b : Assignment X) : Prop where
  pt : ∀ z, Γ z = some .X → a.point z = b.point z
  reg : ∀ z, isSet Γ z → a.region z = b.region z
  fam : ∀ z, Γ z = some .F → a.family z = b.family z

variable {a b : Assignment X}
theorem agreeExtend (h : Agree Γ a b) (z : String) (k : Dom) (v : Value X k) :
    Agree (Core.bind Γ z (some k)) (extend a z k v) (extend b z k v) := by
  constructor
  · intro j hj
    by_cases hz : j = z
    · subst j; cases k <;> simp_all [Core.bind,extend,update]
    · have eq := h.pt j (by simpa [Core.bind,hz] using hj)
      cases k <;> simp [extend,update,hz,eq]
  · intro j hj
    by_cases hz : j = z
    · subst j; cases k <;> simp_all [isSet,Core.bind,extend,update]
    · have eq := h.reg j (by simpa [isSet,Core.bind,hz] using hj)
      cases k <;> simp [extend,update,hz,eq]
  · intro j hj
    by_cases hz : j = z
    · subst j; cases k <;> simp_all [Core.bind,extend,update]
    · have eq := h.fam j (by simpa [Core.bind,hz] using hj)
      cases k <;> simp [extend,update,hz,eq]

theorem agreeTerm (h : Agree Γ a b) (t : Term) (ok : t.ok Γ) :
    denote s a t = denote s b t := by
  induction t with
  | var z => exact h.reg z ok
  | sing z => simp only [denote,h.pt z (by simpa [Term.ok] using ok)]
  | unionF z => simp only [denote,h.fam z (by simpa [Term.ok] using ok)]
  | neg t ih | interior t ih | cl t ih => simp only [denote,ih ok]
  | meet x y ih jh | join x y ih jh =>
    simp only [Term.ok,Bool.and_eq_true] at ok
    simp only [denote,ih ok.1,jh ok.2]

theorem agreeAtom (h : Agree Γ a b) (p : Atom) (ok : p.ok Γ) : atom s a p = atom s b p := by
  cases p with
  | eq x y =>
    simp [Atom.ok] at ok
    simp only [atom,h.pt x ok.1,h.pt y ok.2]
  | mem x t =>
    simp [Atom.ok] at ok
    simp only [atom,h.pt x ok.1,agreeTerm s h t ok.2]
  | member t f =>
    simp [Atom.ok] at ok
    simp only [atom,h.fam f ok.2,agreeTerm s h t ok.1]
  | opened t | closed t => simp only [atom,agreeTerm s h t ok]
  | sub x y | same x y | disj x y =>
    simp only [Atom.ok,Bool.and_eq_true] at ok
    simp only [atom,agreeTerm s h x ok.1,agreeTerm s h y ok.2]

theorem locality (h : Agree Γ a b) (p : Formula) (ok : p.ok Γ) :
    holds s a p = holds s b p := by
  induction p generalizing Γ a b with
  | atom t => exact agreeAtom s h t ok
  | neg p ih => simp only [holds,ih h ok]
  | conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    simp only [Formula.ok,Bool.and_eq_true] at ok
    simp only [holds,ih h ok.1,jh h ok.2]
  | univ z k p ih | exist z k p ih =>
    simp only [Formula.ok,Bool.and_eq_true] at ok
    have step (v : Value X k) := ih (agreeExtend h z k v) ok.2
    simp only [holds,step]

theorem reuse (p q : Formula) (e : Assignment X) (ok : checked σ Γ p = some q)
    (law : satisfies s (close σ p)) : holds s e q := by
  have ha : Agree (fun _ => none) (initial X) e := by
    constructor <;> simp [isSet]
  exact (instantiate s σ p q e ok ((locality s ha _ law.1).mp law.2)).2

#print axioms agreeExtend
#print axioms agreeTerm
#print axioms agreeAtom
#print axioms locality
#print axioms reuse

-- First rewrite by σ, then by τ. Keys introduced by τ stay available
-- even when they were absent from the domain of σ.
def compose (τ : Map) : Map :=
  σ.map (fun p => (p.1,term τ p.2)) ++ τ

theorem lookup_comp (τ : Map) (x : String) :
    lookup x (compose σ τ) = term τ (lookup x σ) := by
  induction σ with
  | nil => simp [compose,term,lookup]
  | cons p rest ih =>
    obtain ⟨z,t⟩ := p
    by_cases h : x = z <;> simp [compose,lookup,h] at *
    exact ih

theorem term_comp (τ : Map) (t : Term) :
    term (compose σ τ) t = term τ (term σ t) := by
  induction t <;> simp_all [term,lookup_comp]

theorem pred_comp (τ : Map) (p : Atom) :
    pred (compose σ τ) p = pred τ (pred σ p) := by
  cases p <;> simp [pred,term_comp]

theorem formula_comp (τ : Map) (p : Formula) :
    formula (compose σ τ) p = formula τ (formula σ p) := by
  induction p <;> simp_all [formula,pred_comp]

theorem env_comp (τ : Map) (e : Assignment X) :
    env s (compose σ τ) e = env s σ (env s τ e) := by
  simp only [env,lookup_comp,terms]

example : checked [("B",.var "A"),("A",.var "B")] (fun _ => some .S)
    (.atom (.sub (.var "A") (.var "B"))) =
    some (.atom (.sub (.var "B") (.var "A"))) := rfl
example : checked [("B",.var "A"),("A",.var "B")] (fun _ => some .S)
    (.univ "A" .S (.atom (.sub (.var "A") (.var "B")))) = none := rfl
example : checked [("A",.var "B")] (fun x => if x = "B" then some .S else none)
    (.exist "B" .C (.atom (.sub (.var "A") (.var "B")))) = none := rfl
example : checked [("A",.var "B")] (fun x => if x = "B" then some .F else none)
    (.atom (.closed (.var "A"))) = none := rfl
example : checked [("A",.unionF "H")] (fun x => if x = "H" then some .F else none)
    (.univ "p" .X (.exist "U" .O (.atom (.mem "p" (.meet (.var "A") (.var "U")))))) =
    some (.univ "p" .X (.exist "U" .O (.atom (.mem "p" (.meet (.unionF "H") (.var "U")))))) := rfl

#print axioms lookup_comp
#print axioms term_comp
#print axioms pred_comp
#print axioms formula_comp
#print axioms env_comp
end MDA.ParallelSubst
