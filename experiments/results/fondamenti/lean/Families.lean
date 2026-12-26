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

namespace MDA.Families
-- Keep the incumbent on ties, as in the Studio scan.
def best (cost : Nat → Nat) (seed : Nat) : List Nat → Nat
  | [] => seed
  | x :: xs => best cost (if cost x < cost seed then x else seed) xs

theorem optimal (cost : Nat → Nat) (seed : Nat) (xs : List Nat) :
    best cost seed xs ∈ seed :: xs ∧
    ∀ y ∈ seed :: xs, cost (best cost seed xs) ≤ cost y := by
  induction xs generalizing seed with
  | nil => simp [best]
  | cons x xs ih =>
    let next := if cost x < cost seed then x else seed
    have bounds : cost next ≤ cost seed ∧ cost next ≤ cost x := by
      unfold next
      split <;> omega
    obtain ⟨hm, hl⟩ := ih next
    rw [best]
    constructor
    · rcases List.mem_cons.mp hm with h | h
      · rw [h]
        unfold next
        split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · intro y hy
      have h := hl next (by simp)
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact Nat.le_trans h bounds.1
      · exact Nat.le_trans h bounds.2
      · exact hl y (List.mem_cons_of_mem _ hy)

#print axioms optimal
end MDA.Families
