import GenLink
/-!
P0.4 · passo induttivo dei quantificatori con i generatori e teorema finale `validate_gen`.
-/
namespace MDA.GenLink
open MDA.Js MDA.ValidateJs MDA.Validate MDA.Core MDA.ValidateLink

theorem fin_quantG {t : Val} {gl : List (String × Val)} (hg : GensOk gl) {fuel : Nat} (ih : IHG t gl fuel)
    {op xs : String} (hq : op = "all" ∨ op = "ex")
    {b : Val} {kv : List (String × Val)} {sc : Scope} {d : Int} {s s1 s2 : St} {w : Val} (D : Dom)
    (hb : TV b) (hrel : CtxRel kv sc) (hfr : ∀ a v, (a, v) ∈ kv → ¬a = xs)
    (hv : visit t (.map gl) fuel b (.map ((xs, .str (tyStr (tyOf D))) :: kv.filter (fun p => p.1 != xs)))
      (.num (d + 1)) s = .ok (w, s1))
    (he : strictEq w (.str "b") s1 = .ok (true, s2)) :
    ∃ τ, check sc (toTree (concreteV gl (.arr [.str op, .str xs, .str (domName D), b]))) = some τ ∧
      Val.str "b" = .str (tyStr τ) := by
  obtain ⟨τ, hτ, rfl⟩ := ih _ _ _ _ _ _ _ hb (ctx_bind hrel xs D) hv
  rw [strictEq_str] at he
  obtain ⟨he, -⟩ := ok_inj he
  have hτb := tyStr_b (of_decide_eq_true he)
  subst hτb
  refine ⟨.b, ?_, rfl⟩
  have h2 : isQuantV (.str op) = true := by rcases hq with rfl | rfl <;> rfl
  rw [concreteV_quant _ _ _ [] (gen_not_quant hg hq) h2]
  have hqb : Validate.quant op = true := by rcases hq with rfl | rfl <;> rfl
  simp only [toTree, check, hqb, dom_name, fresh_none hrel hfr, hτ, if_true]
  rfl


set_option maxHeartbeats 40000000 in
/-- Passo induttivo per `all` ed `ex` con la Map dei generatori. -/
theorem quant_step_gen (t : Val) (gl : List (String × Val)) (hg : GensOk gl) : QuantStepG t gl := by
  intro fuel ih op args kv sc d st w st' hq hargs hrel h
  rw [visit.eq_2] at h
  have hstep : True := trivial
  rcases args with _ | ⟨x, _ | ⟨k, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩⟩
  case cons.cons.cons.nil =>
    have hx := hargs x (by simp)
    have hk := hargs k (by simp)
    have hb := hargs b (by simp)
    clear hargs
    cases hx <;> cases hk
    all_goals
      repeat' (first | (simp only [quant_true hq, strictEq_str_arr] at h) |
        (simp only [strictEq_str_arr] at hstep) | inv2)
    all_goals first
      | exact fin_quantG hg ih hq .X hb hrel ‹_› ‹_› ‹_›
      | exact fin_quantG hg ih hq .O hb hrel ‹_› ‹_› ‹_›
      | exact fin_quantG hg ih hq .C hb hrel ‹_› ‹_› ‹_›
      | exact fin_quantG hg ih hq .S hb hrel ‹_› ‹_› ‹_›
      | exact fin_quantG hg ih hq .F hb hrel ‹_› ‹_› ‹_›
      | exact (kv_contra ‹_› ‹_›).elim
      | (clear ih hg; exfalso; simp_all)
  all_goals
    repeat' (first | (simp only [quant_true hq] at h) | inv2)

set_option maxHeartbeats 1000000 in
/-- `validate(t, gens)` estratto da engine.js: se termina su un albero di simboli e i generatori
non si chiamano `all` o `ex`, `Validate.check` accetta l'albero concretizzato come proposizione
e il valore restituito è `t`. -/
theorem validate_gen (gl : List (String × Val)) (hg : GensOk gl) (t : Val) (fuel : Nat) (st : St) (r : Val) (st' : St)
    (ht : TV t) (h : validate fuel t (.map gl) st = .ok (r, st')) :
    check (fun _ => none) (toTree (concreteV gl t)) = some .b ∧ r = t := by
  simp only [validate] at h
  have hstep : True := trivial
  repeat' (first
    | (have hh := visit_gen t gl (quant_step_gen t gl hg) fuel _ _ _ _ _ _ _ ht ctx_nil hstep; obtain ⟨τ, hτ, rfl⟩ := hh)
    | inv1)
  all_goals exact ⟨by rw [hτ, tyStr_b hc], rfl⟩

theorem not_quantV_of {op : String} (h : isQuantV (.str op) = true) : op = "all" ∨ op = "ex" := by
  simp only [isQuantV, Bool.or_eq_true, beq_iff_eq] at h; exact h

/-- Senza generatori, `concrete` lascia invariato ogni albero accettato da `check`:
`validate_gen` con la Map vuota ridà `validate_correct`. -/
theorem concreteV_nil : ∀ (v : Val) (sc : Scope) (τ : Ty), check sc (toTree v) = some τ → concreteV [] v = v
  | .str x, _, _, _ => rfl
  | .arr [.str op, a], sc, τ, h => by
    obtain ⟨o, σ, ho, ha, _⟩ := check_n1 (by simpa [toTree] using h)
    have hq : isQuantV (.str op) = false := by
      cases hq : isQuantV (.str op)
      · rfl
      · rcases not_quantV_of hq with rfl | rfl <;> simp [op1] at ho
    rw [concreteV_op [a] rfl hq]; simp [concreteV_nil a sc σ ha]
  | .arr [.str op, a, b], sc, τ, h => by
    obtain ⟨o, σ, ρ, ho, ha, hb, _⟩ := check_n2 (by simpa [toTree] using h)
    have hq : isQuantV (.str op) = false := by
      cases hq : isQuantV (.str op)
      · rfl
      · rcases not_quantV_of hq with rfl | rfl <;> simp [op2] at ho
    rw [concreteV_op [a, b] rfl hq]; simp [concreteV_nil a sc σ ha, concreteV_nil b sc ρ hb]
  | .arr [.str op, a, b, c], sc, τ, h => by
    obtain ⟨x, k, d, _, _, hq, _, _, hc, _⟩ := check_n3 (by simpa [toTree] using h)
    have hq' : isQuantV (.str op) = true := by
      simp only [isQuantV, Bool.or_eq_true, beq_iff_eq]
      simp only [Validate.quant, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
      rcases hq with e | e <;> simp [e]
    rw [concreteV_quant a b c [] rfl hq', concreteV_nil c _ _ hc]
  | .undef, _, _, h | .null, _, _, h | .bool _, _, _, h | .num _, _, _, h | .obj _, _, _, h | .map _, _, _, h => by
    simp [toTree, check] at h
  | .arr [], _, _, h => by simp [toTree, check] at h
  | .arr [_], _, _, h => by simp [toTree, check] at h
  | .arr (.undef :: _ :: _), _, _, h | .arr (.null :: _ :: _), _, _, h | .arr (.bool _ :: _ :: _), _, _, h
  | .arr (.num _ :: _ :: _), _, _, h | .arr (.arr _ :: _ :: _), _, _, h | .arr (.obj _ :: _ :: _), _, _, h
  | .arr (.map _ :: _ :: _), _, _, h => by simp [toTree, check] at h
  | .arr (.str _ :: _ :: _ :: _ :: _ :: _), _, _, h => by simp [toTree, check] at h

#print axioms concreteV_nil
#print axioms quant_step_gen
#print axioms validate_gen

end MDA.GenLink
