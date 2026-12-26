import General

/- MDA/1 substitution of an arbitrary region term for a free region variable.
   Formula.ok enforces freshness of every binder in the ambient scope. -/
namespace MDA.Substitution
open Core General
universe u
variable {X : Type u} (s : MDA.Space X) (x : String) (t : Term)

def term : Term → Term
  | .var y => if y = x then t else .var y
  | .sing y => .sing y
  | .unionF f => .unionF f
  | .neg a => .neg (term a)
  | .interior a => .interior (term a)
  | .cl a => .cl (term a)
  | .meet a b => .meet (term a) (term b)
  | .join a b => .join (term a) (term b)

def pred : Atom → Atom
  | .eq a b => .eq a b
  | .mem y a => .mem y (term x t a)
  | .member a f => .member (term x t a) f
  | .sub a b => .sub (term x t a) (term x t b)
  | .same a b => .same (term x t a) (term x t b)
  | .disj a b => .disj (term x t a) (term x t b)
  | .opened a => .opened (term x t a)
  | .closed a => .closed (term x t a)

def formula : Formula → Formula
  | .atom a => .atom (pred x t a)
  | .neg p => .neg (formula p)
  | .conj p q => .conj (formula p) (formula q)
  | .disj p q => .disj (formula p) (formula q)
  | .imp p q => .imp (formula p) (formula q)
  | .iff p q => .iff (formula p) (formula q)
  | .univ y d p => .univ y d (formula p)
  | .exist y d p => .exist y d (formula p)

def assign (e : Assignment X) : Assignment X :=
  extend e x .S (denote s e t)

theorem terms (e : Assignment X) (a : Term) :
    denote s e (term x t a) = denote s (assign s x t e) a := by
  induction a with
  | var y => by_cases h : y = x <;> simp [term,denote,assign,extend,update,h]
  | _ => simp_all [term,denote,assign,extend]

theorem atoms (e : Assignment X) (a : Atom) :
    atom s e (pred x t a) = atom s (assign s x t e) a := by
  cases a <;> simp only [pred,atom,terms] <;> rfl

variable {Γ : Scope} {y : String} {d : Dom}

theorem fresh (a : Term) (ha : a.ok Γ) (hy : Γ y = none) (e : Assignment X)
    (v : Value X d) :
    a.ok (bind Γ y (some d)) ∧ denote s (extend e y d v) a = denote s e a := by
  induction a with
  | var z | sing z | unionF z =>
    have h : z ≠ y := by
      rintro rfl
      simp [Term.ok,isSet,hy] at ha
    cases d <;> simp_all [Term.ok,isSet,Core.bind,denote,extend,update]
  | neg a ih | interior a ih | cl a ih =>
    obtain ⟨ok,eq⟩ := ih ha
    simp only [Term.ok,denote,eq,ok,and_self]
  | meet a b ih jh | join a b ih jh =>
    simp only [Term.ok,Bool.and_eq_true] at ha
    obtain ⟨oa,ea⟩ := ih ha.1
    obtain ⟨ob,eb⟩ := jh ha.2
    simp [Term.ok,denote,oa,ob,ea,eb]

theorem weaken (a : Term) (ha : a.ok Γ) (hy : Γ y = none) (d : Dom) :
    a.ok (Core.bind Γ y (some d)) := by
  induction a with
  | var z | sing z | unionF z =>
    have h : z ≠ y := by
      rintro rfl
      simp [Term.ok,isSet,hy] at ha
    simpa [Term.ok,isSet,Core.bind,h] using ha
  | neg a ih | interior a ih | cl a ih => exact ih ha
  | meet a b ih jh | join a b ih jh =>
    simp only [Term.ok,Bool.and_eq_true] at *
    exact ⟨ih ha.1,jh ha.2⟩

theorem swap {α : Type u} (e : String → α) (h : y ≠ x) (a b : α) :
    update (update e x a) y b = update (update e y b) x a := by
  funext z
  by_cases q : z = y
  · subst z; simp [update,h]
  · simp [update,q]

theorem commute (ht : t.ok Γ) (hy : Γ y = none) (h : y ≠ x)
    (e : Assignment X) (v : Value X d) :
    assign s x t (extend e y d v) = extend (assign s x t e) y d v := by
  unfold assign
  rw [(fresh s t ht hy e v).2]
  cases d <;> simp only [extend,swap x _ h]

theorem formulas (p : Formula) (e : Assignment X) (ht : t.ok Γ)
    (hp : p.ok (Core.bind Γ x (some .S))) :
    holds s e (formula x t p) = holds s (assign s x t e) p := by
  induction p generalizing Γ e with
  | atom a => exact atoms s x t e a
  | neg a ih => simp only [formula,holds,ih e ht hp]
  | conj a b ih jh | disj a b ih jh | imp a b ih jh | iff a b ih jh =>
    simp only [Formula.ok,Bool.and_eq_true] at hp
    simp only [formula,holds,ih e ht hp.1,jh e ht hp.2]
  | univ z k a ih | exist z k a ih =>
    simp only [Formula.ok,Bool.and_eq_true,Option.isNone_iff_eq_none] at hp
    have hz : z ≠ x := by
      intro hx; subst z; simp [Core.bind] at hp
    have he : Γ z = none := by simpa [Core.bind,hz] using hp.1
    have hs : Core.bind (Core.bind Γ x (some .S)) z (some k) =
        Core.bind (Core.bind Γ z (some k)) x (some .S) := swap x Γ hz _ _
    have step (v : Value X k) := ih (extend e z k v) (weaken t ht he k) (hs ▸ hp.2)
    simp only [formula,holds,step,commute s x t ht he hz]

theorem termOK (a : Term) (ht : t.ok Γ) (ha : a.ok (Core.bind Γ x (some .S))) :
    (term x t a).ok Γ := by
  induction a with
  | var z | sing z | unionF z =>
    by_cases h : z = x <;> simp_all [term,Term.ok,isSet,Core.bind]
  | neg a ih | interior a ih | cl a ih => exact ih ha
  | meet a b ih jh | join a b ih jh =>
    simp only [term,Term.ok,Bool.and_eq_true] at *
    exact ⟨ih ha.1,jh ha.2⟩

theorem predOK (a : Atom) (ht : t.ok Γ) (ha : a.ok (Core.bind Γ x (some .S))) :
    (pred x t a).ok Γ := by
  have keep (z : String) (k : Dom) (ne : k ≠ .S)
      (hz : (Core.bind Γ x (some .S) z == some k) = true) : (Γ z == some k) = true := by
    by_cases h : z = x
    · simp [Core.bind,h,Ne.symm ne] at hz
    · simpa [Core.bind,h] using hz
  cases a <;> simp only [pred,Atom.ok,Bool.and_eq_true] at *
  · exact ⟨keep _ .X (by decide) ha.1,keep _ .X (by decide) ha.2⟩
  · exact ⟨keep _ .X (by decide) ha.1,termOK x t _ ht ha.2⟩
  · exact ⟨termOK x t _ ht ha.1,keep _ .F (by decide) ha.2⟩
  all_goals first | exact ⟨termOK x t _ ht ha.1,termOK x t _ ht ha.2⟩ | exact termOK x t _ ht ha

theorem formulaOK (p : Formula) (ht : t.ok Γ) (hp : p.ok (Core.bind Γ x (some .S))) :
    (formula x t p).ok Γ := by
  induction p generalizing Γ with
  | atom a => exact predOK x t a ht hp
  | neg a ih => exact ih ht hp
  | conj a b ih jh | disj a b ih jh | imp a b ih jh | iff a b ih jh =>
    simp only [formula,Formula.ok,Bool.and_eq_true] at *
    exact ⟨ih ht hp.1,jh ht hp.2⟩
  | univ z k a ih | exist z k a ih =>
    simp only [formula,Formula.ok,Bool.and_eq_true,Option.isNone_iff_eq_none] at *
    have hz : z ≠ x := by intro hx; subst z; simp [Core.bind] at hp
    have he : Γ z = none := by simpa [Core.bind,hz] using hp.1
    have hs : Core.bind (Core.bind Γ x (some .S)) z (some k) =
        Core.bind (Core.bind Γ z (some k)) x (some .S) := swap x Γ hz _ _
    exact ⟨he,ih (weaken t ht he k) (hs ▸ hp.2)⟩

def checked (ctx : Scope) (p : Formula) : Option Formula :=
  if (ctx x).isNone && t.ok ctx && p.ok (Core.bind ctx x (some .S))
  then some (formula x t p) else none

theorem checkedSound (p q : Formula) (e : Assignment X) (h : checked x t Γ p = some q) :
    q.ok Γ ∧ (holds s e q ↔ holds s (assign s x t e) p) := by
  unfold checked at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    cases h
    exact ⟨formulaOK x t p ok.1.2 ok.2, Iff.of_eq (formulas s x t p e ok.1.2 ok.2)⟩
  · contradiction

theorem instantiate (p q : Formula) (e : Assignment X) (h : checked x t Γ p = some q)
    (law : holds s e (.univ x .S p)) : holds s e q :=
  (checkedSound s x t p q e h).2.mpr (law (denote s e t) trivial)

-- No region may become bound accidentally. Point and family sorts are distinct.
example : checked "A" (.var "B") (fun y => if y = "B" then some .S else none)
    (.exist "B" .S (.atom (.sub (.var "A") (.var "B")))) = none := rfl
example : checked "A" (.var "p") (fun y => if y = "p" then some .X else none)
    (.atom (.opened (.var "A"))) = none := rfl
example : checked "A" (.cl (.var "D")) (fun y => if y = "D" then some .C else none)
    (.univ "p" .X (.exist "U" .O (.atom (.mem "p" (.meet (.var "A") (.var "U")))))) =
    some (.univ "p" .X (.exist "U" .O (.atom (.mem "p" (.meet (.cl (.var "D")) (.var "U")))))) := rfl

#print axioms terms
#print axioms atoms
#print axioms fresh
#print axioms weaken
#print axioms swap
#print axioms commute
#print axioms formulas
#print axioms termOK
#print axioms predOK
#print axioms formulaOK
#print axioms checkedSound
#print axioms instantiate
end MDA.Substitution
