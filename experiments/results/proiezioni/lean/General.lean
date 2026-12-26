import Core
import Separation
import Cofinite

namespace MDA.General
open MDA.Core
universe u
variable {X : Type u}
abbrev Region (X : Type u) := X → Prop
abbrev Family (X : Type u) := Region X → Prop

-- No arbitrary default point. This also interprets the empty carrier.
structure Assignment (X : Type u) where
 point : String → Option X
 region : String → Region X
 family : String → Family X

def initial (X : Type u) : Assignment X :=
 ⟨fun _ => none, fun _ _ => False, fun _ _ => False⟩

def update {α : Type u} (e : String → α) (x : String) (v : α) :=
 fun y => if y = x then v else e y

variable (s : MDA.Space X) (e : Assignment X)
def denote : Term → Region X
 | .var x => e.region x
 | .sing x => fun i => e.point x = some i
 | .unionF f => fun i => ∃ a, e.family f a ∧ a i
 | .neg a => fun i => ¬ denote a i
 | .interior a => fun i => ∃ U, s.opens U ∧ (∀ j, U j → denote a j) ∧ U i
 | .cl a => fun i => ∀ U, s.opens U → U i → ∃ j, U j ∧ denote a j
 | .meet a b => fun i => denote a i ∧ denote b i
 | .join a b => fun i => denote a i ∨ denote b i

def atom : Atom → Prop
 | .eq x y => e.point x = e.point y
 | .mem x a => ∃ i, e.point x = some i ∧ denote s e a i
 | .member a f => e.family f (denote s e a)
 | .sub a b => ∀ i, denote s e a i → denote s e b i
 | .disj a b => ∀ i, ¬(denote s e a i ∧ denote s e b i)
 | .same a b => ∀ i, denote s e a i ↔ denote s e b i
 | .opened a => s.opens (denote s e a)
 | .closed a => s.opens (fun i => ¬ denote s e a i)

def Value (X : Type u) : Dom → Type u
 | .X => X
 | .F => Family X
 | .S | .O | .C => Region X

def allowed : (d : Dom) → Value X d → Prop
 | .O, U => s.opens U
 | .C, U => s.opens (fun i => ¬ U i)
 | .X, _ | .S, _ | .F, _ => True

def extend (x : String) : (d : Dom) → Value X d → Assignment X
 | .X, i => {e with point := update e.point x (some i)}
 | .F, F => {e with family := update e.family x F}
 | .S, U => {e with region := update e.region x U}
 | .O, U => {e with region := update e.region x U}
 | .C, U => {e with region := update e.region x U}

def holds (s : MDA.Space X) (e : Assignment X) : Formula → Prop
 | .atom a => atom s e a
 | .neg a => ¬ holds s e a
 | .conj a b => holds s e a ∧ holds s e b
 | .disj a b => holds s e a ∨ holds s e b
 | .imp a b => holds s e a → holds s e b
 | .iff a b => holds s e a ↔ holds s e b
 | .univ x d a => ∀ v : Value X d, allowed s d v → holds s (extend e x d v) a
 | .exist x d a => ∃ v : Value X d, allowed s d v ∧ holds s (extend e x d v) a

def satisfies (s : MDA.Space X) (f : Formula) : Prop :=
 f.ok (fun _ => none) = true ∧ holds s (initial X) f

def t1 : Formula := .univ "x" .X (.atom (.closed (.sing "x")))
def discrete : Formula := .univ "A" .S (.atom (.opened (.var "A")))
def t2 : Formula := .univ "x" .X (.univ "y" .X (.exist "U" .O (.exist "V" .O
 (.imp (.neg (.atom (.eq "x" "y"))) (.conj (.atom (.mem "x" (.var "U")))
 (.conj (.atom (.mem "y" (.var "V"))) (.atom (.disj (.var "U") (.var "V")))))))))

theorem t1_spec : satisfies s t1 ↔ MDA.T1 s := by
 rw [satisfies, and_iff_right (by decide)]
 simp [t1, holds, allowed, extend, atom, denote, update, MDA.T1, ne_eq, eq_comm]
 exact Iff.rfl

theorem discrete_spec : satisfies s discrete ↔ MDA.Discrete s := by
 rw [satisfies, and_iff_right (by decide)]
 simp [discrete, holds, allowed, extend, atom, denote, update, MDA.Discrete]
 exact Iff.rfl

theorem t2_spec : satisfies s t2 ↔ MDA.T2 s := by
 rw [satisfies, and_iff_right (by decide)]
 simp [t2, holds, allowed, extend, atom, denote, update, MDA.T2]
 constructor
 · intro h x y ne
   obtain ⟨U,hu,V,hv,p⟩ := h x y
   exact ⟨U,hu,V,hv,p ne⟩
 · intro h x y
   by_cases ne : x = y
   · exact ⟨_,s.empty,_,s.empty,fun k => False.elim (k ne)⟩
   obtain ⟨U,hu,V,hv,p⟩ := h x y ne
   exact ⟨U,hu,V,hv,fun _ => p⟩

theorem separation : satisfies s t2 → satisfies s t1 :=
 fun h => (t1_spec s).mpr (MDA.hausdorff_t1 s ((t2_spec s).mp h))

def cofinite : MDA.Space Nat :=
 ⟨Cofinite.IsOpen, Cofinite.empty, Cofinite.whole, fun _ _ => Cofinite.inter, Cofinite.unions⟩

theorem infinite_counterexample :
    satisfies cofinite t1 ∧ ¬ satisfies cofinite discrete ∧ ¬ satisfies cofinite t2 := by
 refine ⟨(t1_spec _).mpr ?_, fun h => Cofinite.notOpenSingle 0 ((discrete_spec _).mp h _), ?_⟩
 · intro x
   simpa [ne_eq, eq_comm] using Cofinite.closedSingle x
 · intro h
   apply Cofinite.notT2
   intro x y
   by_cases eq : x = y
   · exact ⟨_,_,Cofinite.empty,Cofinite.empty,fun k => False.elim (k eq)⟩
   obtain ⟨U,V,u,v,p⟩ := (t2_spec _).mp h x y eq
   exact ⟨U,V,u,v,fun _ => p⟩
#print axioms separation
#print axioms infinite_counterexample
end MDA.General
namespace MDA.General
open MDA.Core
variable {X : Type u} (s : MDA.Space X)
def openUnion : Formula := (.univ "B" .F (.imp (.univ "A" .S (.imp (.atom (.member (.var "A") "B")) (.atom (.opened (.var "A"))))) (.atom (.opened (.unionF "B")))))
theorem openUnion_valid : satisfies s openUnion := by
 rw [satisfies, and_iff_right (by decide)]
 simp [openUnion, holds, allowed, extend, atom, denote, update, Value]
 exact s.unions
def coverDef : Formula := (.univ "B" .F (.iff (.univ "x" .X (.atom (.mem "x" (.unionF "B")))) (.univ "x" .X (.exist "A" .S (.conj (.atom (.member (.var "A") "B")) (.atom (.mem "x" (.var "A"))))))))
theorem coverDef_valid : satisfies s coverDef := by
 rw [satisfies, and_iff_right (by decide)]
 simp [coverDef, holds, allowed, extend, atom, denote, update, Value]
def basis : Formula := (.univ "B" .F (.imp (.univ "A" .S (.imp (.atom (.member (.var "A") "B")) (.atom (.opened (.var "A"))))) (.iff (.univ "U" .O (.univ "x" .X (.imp (.atom (.mem "x" (.var "U"))) (.exist "V" .O (.conj (.atom (.member (.var "V") "B")) (.conj (.atom (.mem "x" (.var "V"))) (.atom (.sub (.var "V") (.var "U"))))))))) (.univ "U" .O (.exist "D" .F (.conj (.univ "W" .S (.imp (.atom (.member (.var "W") "D")) (.atom (.member (.var "W") "B")))) (.atom (.same (.var "U") (.unionF "D")))))))))
theorem basis_valid : satisfies s basis := by
 rw [satisfies, and_iff_right (by decide)]
 simp [basis, holds, allowed, extend, atom, denote, update, Value]
 intro B hB
 constructor
 · intro h U hU
   refine ⟨fun V => B V ∧ ∀ x, V x → U x, fun V p => p.1, ?_⟩
   intro i
   constructor
   · intro p
     obtain ⟨V,_,b,q,sub⟩ := h U hU i p
     exact ⟨V,⟨b,sub⟩,q⟩
   · rintro ⟨V,⟨_,sub⟩,q⟩
     exact sub i q
 · intro h U hU i p
   obtain ⟨D,sub,u⟩ := h U hU
   obtain ⟨V,v,q⟩ := (u i).mp p
   exact ⟨V,hB V (sub V v),sub V v,q,fun j r => (u j).mpr ⟨V,v,r⟩⟩
#print axioms openUnion_valid
#print axioms coverDef_valid
#print axioms basis_valid
end MDA.General
