import ValidateLink
/-!
P0.4 · passo induttivo di `validate` estratto per i quantificatori `all` ed `ex`
(`QuantStep`) e teorema finale `validate_correct`, senza ipotesi aperte.
-/
namespace MDA.ValidateLink
open MDA.Js MDA.ValidateJs MDA.Validate MDA.Core

theorem quant_true {op : String} (hq : op = "all" ∨ op = "ex") (args : List Val) (s : St) :
    ValidateJs.quant (.arr (.str op :: args)) s = .ok (.bool true, s) := by
  rw [quant_run]; rcases hq with rfl | rfl <;> rfl

set_option hygiene false in
macro "inv2" : tactic => `(tactic| first
  | (exact (ok_ne_error h).elim)
  | (exact (ok_ne_error hstep).elim)
  | (have hh := ok_inj hstep; clear hstep; (try simp only [Option.some.injEq, reduceCtorEq, false_and] at hh) <;> obtain ⟨rfl, rfl⟩ := hh)
  | (have hh := ok_inj h; clear h; (try simp only [Option.some.injEq, reduceCtorEq, false_and] at hh) <;> obtain ⟨rfl, rfl⟩ := hh)
  | (js_run at hstep)
  | (split at hstep <;> (try simp only [Val.num.injEq, Val.str.injEq] at *) <;> (try subst_vars))
  | (have hh := condR_eq_ok h; clear h; rcases hh with ⟨hc, h⟩ | ⟨hc, h⟩ <;> (try simp at hc) <;> (try omega) <;> (try subst_vars))
  | (have hh := optR_eq_ok h; clear h; rcases hh with ⟨_, hc, h⟩ | ⟨hc, h⟩ <;> (try simp at hc) <;> (try omega) <;> (try subst_vars))
  | (js_run at h; simp only [thenR_thenR, thenR_condR, thenR_optR] at h)
  | (simp only [thenR_thenR, thenR_condR, thenR_optR] at h)
  | (have hh := thenR_eq_ok h; clear h; obtain ⟨_, _, hstep, h⟩ := hh))

def domName : Dom → String | .X => "X" | .O => "O" | .C => "C" | .S => "S" | .F => "F"

theorem dom_name (D : Dom) : dom (domName D) = some D := by cases D <;> rfl

theorem find_filter (l : List (String × Val)) {x y : String} (hy : y ≠ x) :
    (l.filter (fun p => p.1 != x)).find? (·.1 == y) = l.find? (·.1 == y) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 = x
    · have hpy : (p.1 == y) = false := by simp only [beq_eq_false_iff_ne]; intro e; exact hy (e ▸ hp)
      rw [List.filter_cons_of_neg (by simp [hp]), ih, List.find?_cons_of_neg (by simp [hpy])]
    · rw [List.filter_cons_of_pos (by simp [hp])]
      by_cases hpy : (p.1 == y) = true
      · simp only [List.find?_cons, hpy]
      · simp only [List.find?_cons, Bool.not_eq_true] at hpy ⊢; simp only [hpy, ih]

theorem ctx_bind {kv : List (String × Val)} {sc : Scope} (hrel : CtxRel kv sc) (x : String) (D : Dom) :
    CtxRel ((x, .str (tyStr (tyOf D))) :: kv.filter (fun p => p.1 != x)) (Core.bind sc x (some D)) := by
  intro y
  by_cases hy : y = x
  · subst hy; simp [Core.bind]
  · have hxy : (x == y) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hy e.symm
    rw [List.find?_cons_of_neg (by simp [hxy]), find_filter kv hy, hrel y]
    simp [Core.bind, hy]

theorem fresh_none {kv : List (String × Val)} {sc : Scope} {x : String} (hrel : CtxRel kv sc)
    (h : ∀ a v, (a, v) ∈ kv → ¬a = x) : sc x = none := by
  have hr := hrel x
  have hn : kv.find? (·.1 == x) = none := by
    rw [List.find?_eq_none]; intro p hp; simpa using h p.1 p.2 hp
  rw [hn] at hr
  cases hs : sc x with
  | none => rfl
  | some _ => rw [hs] at hr; cases hr

theorem fin_quant {t : Val} {fuel : Nat} (ih : IH t fuel) {op xs : String} (hq : op = "all" ∨ op = "ex")
    {b : Val} {kv : List (String × Val)} {sc : Scope} {d : Int} {s s1 s2 : St} {w : Val} (D : Dom)
    (hb : TV b) (hrel : CtxRel kv sc) (hfr : ∀ a v, (a, v) ∈ kv → ¬a = xs)
    (hv : visit t (.map []) fuel b (.map ((xs, .str (tyStr (tyOf D))) :: kv.filter (fun p => p.1 != xs)))
      (.num (d + 1)) s = .ok (w, s1))
    (he : strictEq w (.str "b") s1 = .ok (true, s2)) :
    ∃ τ, check sc (toTree (.arr [.str op, .str xs, .str (domName D), b])) = some τ ∧ Val.str "b" = .str (tyStr τ) := by
  obtain ⟨τ, hτ, rfl⟩ := ih _ _ _ _ _ _ _ hb (ctx_bind hrel xs D) hv
  rw [strictEq_str] at he
  obtain ⟨he, -⟩ := ok_inj he
  have hτb := tyStr_b (of_decide_eq_true he)
  subst hτb
  refine ⟨.b, ?_, rfl⟩
  have hqb : Validate.quant op = true := by rcases hq with rfl | rfl <;> rfl
  simp only [toTree, check, hqb, dom_name, fresh_none hrel hfr, hτ, if_true]
  rfl

theorem strictEq_str_arr (a : String) (l : List Val) (s : St) :
    strictEq (.str a) (.arr l) s = .ok (false, s) := Eq.trans rfl rfl

theorem kv_contra {kv : List (String × Val)} {x : String} (h1 : ∃ v, (x, v) ∈ kv)
    (h2 : ∀ a v, (a, v) ∈ kv → ¬a = x) : False := by
  obtain ⟨v, hv⟩ := h1; exact h2 x v hv rfl

set_option maxHeartbeats 40000000 in
/-- Passo induttivo per `all` ed `ex`. -/
theorem quant_step (t : Val) : QuantStep t := by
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
      | exact fin_quant ih hq .X hb hrel ‹_› ‹_› ‹_›
      | exact fin_quant ih hq .O hb hrel ‹_› ‹_› ‹_›
      | exact fin_quant ih hq .C hb hrel ‹_› ‹_› ‹_›
      | exact fin_quant ih hq .S hb hrel ‹_› ‹_› ‹_›
      | exact fin_quant ih hq .F hb hrel ‹_› ‹_› ‹_›
      | exact (kv_contra ‹_› ‹_›).elim
      | (clear ih; exfalso; simp_all)
  all_goals
    repeat' (first | (simp only [quant_true hq] at h) | inv2)

#print axioms quant_step

/-- `validate(t)` estratto da engine.js: se termina senza eccezione su un albero di
simboli, `Validate.check` lo accetta come proposizione e il valore restituito è `t`. -/
theorem validate_correct (t : Val) (fuel : Nat) (st : St) (r : Val) (st' : St) (ht : TV t)
    (h : validate fuel t .undef st = .ok (r, st')) :
    check (fun _ => none) (toTree t) = some .b ∧ r = t :=
  validate_sound t (quant_step t) fuel st r st' ht h

#print axioms validate_correct

/-- Con `Validate.validate_ok`: la traduzione dell'albero accettato è una formula chiusa ben formata. -/
theorem validate_formula_ok (t : Val) (fuel : Nat) (st : St) (r : Val) (st' : St) (ht : TV t)
    (h : validate fuel t .undef st = .ok (r, st')) :
    ∃ f, formula (toTree t) = some f ∧ f.ok (fun _ => none) = true :=
  validate_ok (validate_correct t fuel st r st' ht h).1

#print axioms validate_formula_ok

end MDA.ValidateLink
