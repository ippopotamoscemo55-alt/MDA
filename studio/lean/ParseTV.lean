import Parse
import ValidateLink

namespace MDA.Parse
open MDA.Js MDA.ValidateLink

mutual
def value : Sx → Val
  | .atom x => .str x
  | .list xs => .arr (values xs)
def values : Items → List Val
  | .nil => []
  | .cons x xs => value x :: values xs
end

/-- Success implies the validator's tree invariant even for arbitrary input tokens
and a nonempty unconsumed suffix. No assumption that the tokens came from print. -/
theorem parsed_shape (ok : String → Bool) (n : Nat) :
    (∀ ts a r, term ok n ts = some (a,r) → TV (value a)) ∧
    (∀ ts xs r, items ok n ts = some (xs,r) → ∀ v ∈ values xs, TV v) := by
  induction n with
  | zero => constructor <;> intros <;> simp_all [term, items]
  | succ n ih =>
    constructor
    · intro ts a r h
      cases ts with
      | nil => simp [term] at h
      | cons t ts =>
        cases t with
        | rp => simp [term] at h
        | sym s =>
          simp [term] at h
          obtain ⟨_, rfl, rfl⟩ := h
          exact TV.leaf s
        | lp =>
          rw [term] at h
          split at h
          · rename_i s xs tail he
            cases h
            apply TV.node
            intro v hv
            exact ih.2 _ _ _ he v (List.mem_cons_of_mem _ hv)
          · cases h
    · intro ts xs r h
      cases ts with
      | nil => cases h; simp [values]
      | cons t ts =>
        cases t with
        | rp => cases h; simp [values]
        | lp | sym =>
          rw [items] at h <;> try simp
          split at h
          · rename_i a rem ha
            split at h
            · rename_i ys tail hy
              cases h
              intro v hv
              change v ∈ value a :: values ys at hv
              rcases List.mem_cons.mp hv with rfl | hv
              · exact ih.1 _ _ _ ha
              · exact ih.2 _ _ _ hy v hv
            · cases h
          · cases h

/-- For a complete token stream, TV need no longer be supplied by the caller. -/
theorem parsed_validate {ok n ts a} (hp : term ok n ts = some (a, []))
    (hq : QuantStep (value a)) {fuel st r st'}
    (hv : MDA.ValidateJs.validate fuel (value a) .undef st = .ok (r, st')) :
    MDA.Validate.check (fun _ => none) (toTree (value a)) = some .b ∧ r = value a :=
  validate_sound _ hq _ _ _ _ ((parsed_shape ok n).1 _ _ _ hp) hv

#print axioms parsed_shape
#print axioms parsed_validate
end MDA.Parse
