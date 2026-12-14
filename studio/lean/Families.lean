-- Semantics of the exact unionFamily fold emitted by certificate.js.
namespace MDA.Families

def unionFrom (sets : List Nat) (f z : Nat) :=
  sets.foldl (fun u b => if f.testBit b then u ||| b else u) z

theorem union_spec (sets : List Nat) (f z i : Nat) :
    (unionFrom sets f z).testBit i = true ↔
    z.testBit i = true ∨ ∃ b ∈ sets, f.testBit b = true ∧ b.testBit i = true := by
  induction sets generalizing z with
  | nil => simp [unionFrom]
  | cons b bs ih =>
    change (unionFrom bs f (if f.testBit b then z ||| b else z)).testBit i = true ↔ _
    rw [ih]
    cases h : f.testBit b <;> simp [h, Nat.testBit_or, or_assoc]

theorem member_union (n f i : Nat) :
    (unionFrom (List.range (2^n)) f 0).testBit i = true ↔
    ∃ b < 2^n, f.testBit b = true ∧ b.testBit i = true := by
  simp [union_spec]

theorem cover_iff (n f : Nat) :
    (∀ i < n, (unionFrom (List.range (2^n)) f 0).testBit i = true) ↔
    (∀ i < n, ∃ b < 2^n, f.testBit b = true ∧ b.testBit i = true) := by
  simp only [member_union]

#print axioms union_spec
#print axioms member_union
#print axioms cover_iff
end MDA.Families
