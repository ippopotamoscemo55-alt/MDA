import General

/- Semantic certificates for directed paths, independent of the finite catalogue. -/
namespace MDA.MoveProof
open MDA.Core MDA.General
universe u

def Includes (a b : Term) : Prop :=
  ∀ {X : Type u} (s : Space X) (e : Assignment X) i, denote s e a i → denote s e b i

def Entails (a b : Formula) : Prop :=
  ∀ {X : Type u} (s : Space X) (e : Assignment X), holds s e a → holds s e b

variable {a b c : Term} {p q r : Formula} {x : String} {d : Dom}

theorem ident : Entails.{u} p p := fun _ _ h => h
theorem leftPart : Entails.{u} (.conj p q) p := fun _ _ h => h.1
theorem rightPart : Entails.{u} (.conj p q) q := fun _ _ h => h.2
theorem leftChoice : Entails.{u} p (.disj p q) := fun _ _ h => Or.inl h
theorem rightChoice : Entails.{u} q (.disj p q) := fun _ _ h => Or.inr h
theorem doubleIntro : Entails.{u} p (.neg (.neg p)) := fun _ _ h hn => hn h
theorem doubleElim : Entails.{u} (.neg (.neg p)) p :=
  fun _ _ h => Classical.byContradiction h
#print axioms doubleElim
theorem chain (q : Formula) (h : Entails.{u} p q) (k : Entails.{u} q r) : Entails.{u} p r :=
  fun s e v => k s e (h s e v)
theorem closed {X : Type u} (s : Space X) (h : Entails.{u} p q)
    (ok : q.ok (fun _ => none) = true) : satisfies s p → satisfies s q :=
  fun hp => ⟨ok, h s _ hp.2⟩

theorem shrink : Includes.{u} (.interior a) a := by
  rintro X s e i ⟨_, _, sub, hi⟩
  exact sub i hi
theorem enlarge : Includes.{u} a (.cl a) := fun _ _ i hi _ _ hu => ⟨i, hu, hi⟩
theorem innerOuter : Includes.{u} (.interior a) (.cl a) :=
  fun s e i h => enlarge s e i (shrink s e i h)
theorem meetJoin : Includes.{u} (.meet a b) (.join a b) := fun _ _ _ h => Or.inl h.1
theorem complement (h : Includes.{u} a b) : Includes.{u} (.neg b) (.neg a) :=
  fun s e i hn ha => hn (h s e i ha)
theorem closure (h : Includes.{u} a b) : Includes.{u} (.cl a) (.cl b) := by
  intro X s e i ha U ho hu
  obtain ⟨j,hj,hv⟩ := ha U ho hu
  exact ⟨j,hj,h s e j hv⟩
theorem interior (h : Includes.{u} a b) : Includes.{u} (.interior a) (.interior b) := by
  rintro X s e i ⟨U,ho,sub,hi⟩
  exact ⟨U,ho,fun j hj => h s e j (sub j hj),hi⟩
theorem meetL (h : Includes.{u} a b) : Includes.{u} (.meet a c) (.meet b c) :=
  fun s e i v => ⟨h s e i v.1,v.2⟩
theorem meetR (h : Includes.{u} a b) : Includes.{u} (.meet c a) (.meet c b) :=
  fun s e i v => ⟨v.1,h s e i v.2⟩
theorem joinL (h : Includes.{u} a b) : Includes.{u} (.join a c) (.join b c) :=
  fun s e i v => Or.imp (h s e i) id v
theorem joinR (h : Includes.{u} a b) : Includes.{u} (.join c a) (.join c b) :=
  fun s e i v => Or.imp id (h s e i) v
theorem member (h : Includes.{u} a b) : Entails.{u} (.atom (.mem x a)) (.atom (.mem x b)) := by
  rintro X s e ⟨i,hi,ha⟩
  exact ⟨i,hi,h s e i ha⟩
theorem subL (h : Includes.{u} a b) : Entails.{u} (.atom (.sub b c)) (.atom (.sub a c)) :=
  fun s e v i hi => v i (h s e i hi)
theorem subR (h : Includes.{u} a b) : Entails.{u} (.atom (.sub c a)) (.atom (.sub c b)) :=
  fun s e v i hi => h s e i (v i hi)
theorem disjL (h : Includes.{u} a b) : Entails.{u} (.atom (.disj b c)) (.atom (.disj a c)) :=
  fun s e v i hi => v i ⟨h s e i hi.1,hi.2⟩
theorem disjR (h : Includes.{u} a b) : Entails.{u} (.atom (.disj c b)) (.atom (.disj c a)) :=
  fun s e v i hi => v i ⟨hi.1,h s e i hi.2⟩
theorem sameSub : Entails.{u} (.atom (.same a b)) (.atom (.sub a b)) :=
  fun _ _ v i => (v i).mp
theorem andOr : Entails.{u} (.conj p q) (.disj p q) := fun _ _ v => Or.inl v.1
theorem iffImp : Entails.{u} (.iff p q) (.imp p q) := fun _ _ v => v.mp
theorem negative (h : Entails.{u} p q) : Entails.{u} (.neg q) (.neg p) :=
  fun s e hn v => hn (h s e v)
theorem andL (h : Entails.{u} p q) : Entails.{u} (.conj p r) (.conj q r) :=
  fun s e v => ⟨h s e v.1,v.2⟩
theorem andR (h : Entails.{u} p q) : Entails.{u} (.conj r p) (.conj r q) :=
  fun s e v => ⟨v.1,h s e v.2⟩
theorem orL (h : Entails.{u} p q) : Entails.{u} (.disj p r) (.disj q r) :=
  fun s e v => Or.imp (h s e) id v
theorem orR (h : Entails.{u} p q) : Entails.{u} (.disj r p) (.disj r q) :=
  fun s e v => Or.imp id (h s e) v
theorem impL (h : Entails.{u} p q) : Entails.{u} (.imp q r) (.imp p r) :=
  fun s e v a => v (h s e a)
theorem impR (h : Entails.{u} p q) : Entails.{u} (.imp r p) (.imp r q) :=
  fun s e v a => h s e (v a)
theorem underAll (h : Entails.{u} p q) : Entails.{u} (.univ x d p) (.univ x d q) :=
  fun s e v i hi => h s (extend e x d i) (v i hi)
theorem underEx (h : Entails.{u} p q) : Entails.{u} (.exist x d p) (.exist x d q) := by
  rintro X s e ⟨i,hi,hp⟩
  exact ⟨i,hi,h s (extend e x d i) hp⟩

theorem allOpen : Entails.{u} (.univ x .S p) (.univ x .O p) :=
  fun _ _ h U _ => h U trivial
theorem allClosed : Entails.{u} (.univ x .S p) (.univ x .C p) :=
  fun _ _ h U _ => h U trivial
theorem exOpen : Entails.{u} (.exist x .O p) (.exist x .S p) := by
  rintro X s e ⟨U,_,h⟩
  exact ⟨U,trivial,h⟩
theorem exClosed : Entails.{u} (.exist x .C p) (.exist x .S p) := by
  rintro X s e ⟨U,_,h⟩
  exact ⟨U,trivial,h⟩
theorem nonpoint (hd : d ≠ .X) : Entails.{u} (.univ x d p) (.exist x d p) := by
  intro X s e h
  have hw : ∃ v, allowed s d v := by
    cases d with
    | X => contradiction
    | S | F => exact ⟨fun _ => False,trivial⟩
    | O => exact ⟨fun _ => False,s.empty⟩
    | C =>
      refine ⟨fun _ => False, ?_⟩
      change s.opens (fun _ => ¬ False)
      simpa using s.total
  obtain ⟨v,hv⟩ := hw
  exact ⟨v,hv,h v hv⟩

theorem updates {A : Type u} (f : String → A) {x y : String} (hne : x ≠ y) (a b : A) :
    update (update f x a) y b = update (update f y b) x a := by
  funext z
  by_cases h : z = x
  · simp [update, h, hne]
  · simp [update, h]

theorem commute {X : Type u} (e : Assignment X) {x y : String} (hne : x ≠ y)
    (d k : Dom) (i : Value X d) (j : Value X k) :
    extend (extend e x d i) y k j = extend (extend e y k j) x d i := by
  cases d <;> cases k <;> simp only [extend] <;> first | rfl | rw [updates _ hne]

theorem uniform {y : String} {k : Dom} (hne : x ≠ y) :
    Entails.{u} (.exist x d (.univ y k p)) (.univ y k (.exist x d p)) := by
  rintro X s e ⟨i,hi,h⟩ j hj
  refine ⟨i,hi,?_⟩
  rw [← commute e hne d k i j]
  exact h j hj

#print axioms chain
#print axioms closed
#print axioms nonpoint
#print axioms uniform
end MDA.MoveProof
