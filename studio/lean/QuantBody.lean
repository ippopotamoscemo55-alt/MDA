import ValidateLink
namespace MDA.ValidateLink
open MDA.Js MDA.ValidateJs MDA.Validate MDA.Core

/-- A fresh JS binding does not remove any existing entry. -/
theorem fresh_scope {kv : List (String × Val)} {sc : Scope} {x : String}
    (hr : CtxRel kv sc) (hx : kv.any (·.1 == x) = false) (d : Dom) :
    sc x = none ∧ CtxRel ((x, .str (tyStr (tyOf d))) :: kv.filter (·.1 != x))
      (bind sc x (some d)) := by
  have hn : ∀ p ∈ kv, p.1 ≠ x := by simpa using hx
  have hf : kv.filter (·.1 != x) = kv := List.filter_eq_self.mpr fun p hp => by simp [hn p hp]
  have h0 := hr x
  rw [List.find?_eq_none.mpr (by simpa using hn)] at h0
  constructor
  · cases h : sc x <;> simp [h] at h0 ⊢
  · rw [hf]
    intro y
    by_cases h : y = x
    · simp [MDA.Core.bind, h]
    · simp [MDA.Core.bind, h, Ne.symm h, hr y]

/-- The recursive call of the extracted quantifier branch checks its body
in the extended scope, including the case of nested quantifiers. -/
theorem quant_body {t : Val} {fuel : Nat} (ih : IH t fuel)
    {op x k : String} {b : Val} {kv : List (String × Val)} {sc : Scope}
    {d : Dom} {depth : Int} {st st' : St} {w : Val}
    (hq : op = "all" ∨ op = "ex") (hb : TV b) (hr : CtxRel kv sc)
    (hx : kv.any (·.1 == x) = false) (hd : dom k = some d)
    (hv : visit t (.map []) fuel b
      (.map ((x, .str (tyStr (tyOf d))) :: kv.filter (·.1 != x)))
      (.num depth) st = .ok (w, st')) (hw : w = .str "b") :
    check sc (toTree (.arr [.str op, .str x, .str k, b])) = some .b := by
  obtain ⟨hn, he⟩ := fresh_scope hr hx d
  obtain ⟨τ, hc, ht⟩ := ih _ _ _ _ _ _ _ hb he hv
  have ht' : τ = .b := by cases τ <;> simp_all only [tyStr, hw, Val.str.injEq, reduceCtorEq, String.reduceEq]
  subst τ
  rcases hq with rfl | rfl <;> simp [toTree, check, MDA.Validate.quant, hd, hn, hc]

theorem quant_domain {k : String} {s s' : St}
    (h : includes (.arr [.str "X", .str "O", .str "C", .str "S", .str "F"]) (.str k) s =
      .ok (true, s')) :
    ∃ d, dom k = some d ∧ tyStr (tyOf d) =
      (if k = "X" then "p" else if k = "F" then "f" else "s") := by
  by_cases hx : "X" = k
  · subst k; exact ⟨.X, rfl, rfl⟩
  by_cases ho : "O" = k
  · subst k; exact ⟨.O, rfl, rfl⟩
  by_cases hc : "C" = k
  · subst k; exact ⟨.C, rfl, rfl⟩
  by_cases hs : "S" = k
  · subst k; exact ⟨.S, rfl, rfl⟩
  by_cases hf : "F" = k
  · subst k; exact ⟨.F, rfl, rfl⟩
  simp [hx, ho, hc, hs, hf] at h

#print axioms quant_body
#print axioms quant_domain
end MDA.ValidateLink
