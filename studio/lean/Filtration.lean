import Modal

/- Finite filtration of arbitrary spaces. Only the finitely many recorded
   open tests participate in accessibility. Non-open observations still
   distinguish points. No separation or non-emptiness assumption. -/
namespace MDA.Filtration
open MDA.Core MDA.General MDA.Discovery MDA.Modal
universe u
variable {X : Type u}

noncomputable def code (ts : List (Region X)) (x : X) : List Bool := by
  classical
  exact ts.map (fun p => decide (p x))

def Cell (ts : List (Region X)) := {b : List Bool // ∃ x, code ts x = b}

variable (ts : List (Region X))
noncomputable def project (x : X) : Cell ts := ⟨code ts x, x, rfl⟩
noncomputable def rep (a : Cell ts) : X := Classical.choose a.property

theorem sectionRep (a : Cell ts) : project ts (rep ts a) = a :=
  Subtype.ext (Classical.choose_spec a.property)

theorem agreeCode (x y : X) (h : code ts x = code ts y) :
    ∀ p ∈ ts, p x ↔ p y := by
  classical
  induction ts with
  | nil => simp
  | cons q qs ih =>
    simp only [code, List.map_cons, List.cons.injEq] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hh
    · simpa using h.1
    · exact ih h.2 p hh

theorem agree (x : X) (p : Region X) (hp : p ∈ ts) :
    p (rep ts (project ts x)) ↔ p x :=
  agreeCode ts _ x (Classical.choose_spec (project ts x).property) p hp

def codes : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (codes n).map (false :: ·) ++ (codes n).map (true :: ·)

theorem lengthCodes (n : Nat) : (codes n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [codes, ih, Nat.pow_succ, Nat.mul_two]

theorem memberCodes (b : List Bool) : b ∈ codes b.length := by
  induction b with
  | nil => simp [codes]
  | cons a b ih =>
    cases a <;> simp [codes, ih]

-- Finiteness via explicit injection into the enumerated binary strings.
theorem finiteCells :
    ∃ (l : List (List Bool)) (f : Cell ts → List Bool),
      l.length = 2^ts.length ∧ (∀ a, f a ∈ l) ∧ (∀ a b, f a = f b → a = b) := by
  refine ⟨codes ts.length, fun a => a.val, lengthCodes _, ?_, fun _ _ h => Subtype.ext h⟩
  rintro ⟨b,x,rfl⟩
  have h : (code ts x).length = ts.length := by simp [code]
  simpa only [h] using memberCodes (code ts x)

variable (s : Space X)

def follows (x y : X) : Prop := ∀ p ∈ ts, s.opens p → p x → p y

theorem coneOpen (x : X) : s.opens (follows ts s x) := by
  classical
  induction ts with
  | nil =>
    have e : follows [] s x = (fun _ => True) := by funext y; simp [follows]
    rw [e]
    exact s.total
  | cons p ps ih =>
    by_cases ok : s.opens p ∧ p x
    · have e : follows (p :: ps) s x = (fun y => p y ∧ follows ps s x y) := by
        funext y
        simp [follows,ok.1,ok.2]
      rw [e]
      exact s.inter _ _ ok.1 ih
    · have e : follows (p :: ps) s x = follows ps s x := by
        funext y
        apply propext
        constructor
        · exact fun h q hq => h q (List.mem_cons_of_mem _ hq)
        · intro h q hq ho hx
          rcases List.mem_cons.mp hq with rfl | hq
          · exact False.elim (ok ⟨ho,hx⟩)
          · exact h q hq ho hx
      rw [e]
      exact ih

noncomputable def frame : Frame (Cell ts) where
  rel a b := follows ts s (rep ts a) (rep ts b)
  refl _ _ _ _ h := h
  trans _ _ _ h g p hp ho hx := g p hp ho (h p hp ho hx)

theorem reach (x y : X) :
    (frame ts s).rel (project ts x) (project ts y) ↔ follows ts s x y := by
  constructor
  · intro h p hp ho hx
    exact (agree ts y p hp).mp (h p hp ho ((agree ts x p hp).mpr hx))
  · intro h p hp ho hx
    exact (agree ts y p hp).mpr (h p hp ho ((agree ts x p hp).mp hx))

def Matches (p : Region X) (q : Region (Cell ts)) := ∀ x, q (project ts x) ↔ p x

theorem box {p : Region X} {q : Region (Cell ts)} (h : Matches ts p q)
    (test : I s p ∈ ts) : Matches ts (I s p) (I (frame ts s).space q) := by
  intro x
  rw [Frame.evalI]
  constructor
  · intro hx
    refine ⟨follows ts s x,coneOpen ts s x,?_,fun _ _ _ hp => hp⟩
    exact fun y hy => (h y).mp (hx _ ((reach ts s x y).mpr hy))
  · intro hx a ha
    rw [← sectionRep ts a] at ha ⊢
    exact (h _).mpr (iSub s p _ ((reach ts s x _).mp ha _ test (interior s p) hx))

theorem openTransfer {p : Region X} {q : Region (Cell ts)} (h : Matches ts p q)
    (test : p ∈ ts) : (frame ts s).space.opens q ↔ s.opens p := by
  constructor
  · intro ho
    apply (openTest s p).mpr
    intro x hx
    refine ⟨follows ts s x,coneOpen ts s x,?_,fun _ _ _ hp => hp⟩
    exact fun y hy => (h y).mp (ho _ _ ((reach ts s x y).mpr hy) ((h x).mpr hx))
  · intro ho a b r ha
    rw [← sectionRep ts a] at ha r
    rw [← sectionRep ts b] at r ⊢
    exact (h _).mpr ((reach ts s _ _).mp r _ test ho ((h _).mp ha))

#print axioms sectionRep
#print axioms agreeCode
#print axioms agree
#print axioms lengthCodes
#print axioms memberCodes
#print axioms finiteCells
#print axioms coneOpen
#print axioms reach
#print axioms box
#print axioms openTransfer
end MDA.Filtration
