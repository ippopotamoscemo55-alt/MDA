-- Pointwise semantics for the natural-number masks emitted by certificate.js.
namespace MDA.Masks
def mem (a i : Nat) : Prop := a.testBit i = true

theorem meet (a b i : Nat) : mem (a &&& b) i ↔ mem a i ∧ mem b i := by
  simp [mem, Nat.testBit_and]

theorem join (a b i : Nat) : mem (a ||| b) i ↔ mem a i ∨ mem b i := by
  simp [mem, Nat.testBit_or]

theorem compl (n a i : Nat) (hi : i < n) :
    mem ((2^n-1) ^^^ a) i ↔ ¬ mem a i := by
  simp [mem, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi]

theorem sing (x i : Nat) : mem (Nat.shiftLeft 1 x) i ↔ x = i := by
  change mem (1 <<< x) i ↔ _
  simp [mem, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem sub (b a : Nat) : (b &&& a) = b ↔ ∀ i, mem b i → mem a i := by
  constructor
  · intro h i hi
    have hm : mem (b &&& a) i := by rw [h]; exact hi
    exact ((meet b a i).mp hm).2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    specialize h i
    unfold mem at h
    cases hb : b.testBit i <;> simp [hb] at h ⊢
    exact h

def foldInside (a : Nat) (O : List Nat) (z : Nat) :=
  O.foldl (fun u b => if (b &&& a) == b then u ||| b else u) z

theorem inside (a i : Nat) (O : List Nat) (z : Nat) :
    mem (foldInside a O z) i ↔ mem z i ∨ ∃ b ∈ O, (b &&& a) = b ∧ mem b i := by
  induction O generalizing z with
  | nil => simp [foldInside]
  | cons b os ih =>
    change mem (foldInside a os (if (b &&& a) == b then z ||| b else z)) i ↔ _
    rw [ih]
    by_cases h : (b &&& a) = b
    · simp [h, join, or_assoc]
    · simp [h]

theorem interior_spec (a i : Nat) (O : List Nat) :
    mem (foldInside a O 0) i ↔ ∃ b ∈ O, (∀ j, mem b j → mem a j) ∧ mem b i := by
  simp only [inside, sub]
  simp [mem]

#print axioms meet
#print axioms join
#print axioms compl
#print axioms sing
#print axioms sub
#print axioms interior_spec

theorem closure_spec (a i n : Nat) (O : List Nat) (hi : i < n)
    (valid : ∀ b ∈ O, ∀ j, mem b j → j < n) :
    mem ((2^n-1) ^^^ foldInside ((2^n-1) ^^^ a) O 0) i ↔
      ∀ b ∈ O, mem b i → ∃ j, mem b j ∧ mem a j := by
  rw [compl n _ i hi, interior_spec]
  constructor
  · intro hn b hb hx
    apply Classical.byContradiction
    intro he
    apply hn
    refine ⟨b,hb,?_,hx⟩
    intro j hj
    exact (compl n a j (valid b hb j hj)).mpr (fun ha => he ⟨j,hj,ha⟩)
  · intro h
    rintro ⟨b,hb,hs,hx⟩
    obtain ⟨j,hj,ha⟩ := h b hb hx
    exact (compl n a j (valid b hb j hj)).mp (hs j hj) ha
#print axioms closure_spec
end MDA.Masks
