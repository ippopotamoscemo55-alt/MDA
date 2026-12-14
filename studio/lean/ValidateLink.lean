import ValidateJs
import JsRun
import Validate
namespace MDA.ValidateLink
open MDA.Js MDA.ValidateJs MDA.Validate MDA.Core

def tyStr : Ty → String | .p => "p" | .s => "s" | .f => "f" | .b => "b"

def CtxRel (kv : List (String × Val)) (sc : Scope) : Prop :=
  ∀ x, (kv.find? (·.1 == x)).map (·.2) = (sc x).map (fun d => .str (tyStr (tyOf d)))

inductive TV : Val → Prop
  | leaf (x : String) : TV (.str x)
  | node (op : String) (args : List Val) (h : ∀ v ∈ args, TV v) : TV (.arr (.str op :: args))

def toTree : Val → Tree
  | .str x => .leaf x
  | .arr [.str op, a] => .n1 op (toTree a)
  | .arr [.str op, a, b] => .n2 op (toTree a) (toTree b)
  | .arr [.str op, a, b, c] => .n3 op (toTree a) (toTree b) (toTree c)
  | _ => .other

theorem thenR_eq_ok {α β} {r : R α} {k : α → St → R β} {x : β × St} (h : thenR r k = .ok x) :
    ∃ a s, r = .ok (a, s) ∧ k a s = .ok x := by
  cases r with
  | ok p => exact ⟨p.1, p.2, rfl, h⟩
  | error e => cases h

theorem condR_eq_ok {α} {c : Bool} {a b : R α} {x : α × St} (h : condR c a b = .ok x) :
    (c = true ∧ a = .ok x) ∨ (c = false ∧ b = .ok x) := by
  cases c
  · exact .inr ⟨rfl, h⟩
  · exact .inl ⟨rfl, h⟩

theorem thenR_thenR {α β γ} (r : R α) (k1 : α → St → R β) (k2 : β → St → R γ) :
    thenR (thenR r k1) k2 = thenR r (fun a s => thenR (k1 a s) k2) := by
  cases r <;> rfl

theorem thenR_condR {α β} (c : Bool) (x y : R α) (k : α → St → R β) :
    thenR (condR c x y) k = condR c (thenR x k) (thenR y k) := by
  cases c <;> rfl

theorem thenR_optR {β γ} (r : Option Val) (f : Val → R β) (b : R β) (k : β → St → R γ) :
    thenR (optR r f b) k = optR r (fun v => thenR (f v) k) (thenR b k) := by
  cases r <;> rfl

theorem ok_ne_error {α} {e : Exc} {x : α × St} : (Except.error e : R α) = .ok x → False := by
  intro h; cases h

theorem optR_eq_ok {β} {r : Option Val} {f : Val → R β} {b : R β} {x : β × St} (h : optR r f b = .ok x) :
    (∃ v, r = some v ∧ f v = .ok x) ∨ (r = none ∧ b = .ok x) := by
  cases r with
  | some v => exact .inl ⟨v, rfl, h⟩
  | none => exact .inr ⟨rfl, h⟩

set_option hygiene false in
/-- Un passo di inversione di un'esecuzione terminata con `ok`. -/
theorem ok_inj {α} {a b : α} {s t : St} (h : (Except.ok (a, s) : R α) = .ok (b, t)) : a = b ∧ s = t := by
  cases h; exact ⟨rfl, rfl⟩

set_option hygiene false in
macro "inv1" : tactic => `(tactic| first
  | (exact (ok_ne_error h).elim)
  | (exact (ok_ne_error hstep).elim)
  | (have hh := ok_inj hstep; clear hstep; (try simp only [Option.some.injEq, reduceCtorEq, false_and] at hh) <;> obtain ⟨rfl, rfl⟩ := hh)
  | (have hh := ok_inj h; clear h; (try simp only [Option.some.injEq, reduceCtorEq, false_and] at hh) <;> obtain ⟨rfl, rfl⟩ := hh)
  | (js_run at hstep)
  | (have hh := condR_eq_ok hstep; clear hstep; rcases hh with ⟨hc, hstep⟩ | ⟨hc, hstep⟩ <;> (try simp at hc) <;> (try omega) <;> (try subst_vars))
  | (have hh := optR_eq_ok hstep; clear hstep; rcases hh with ⟨_, hc, hstep⟩ | ⟨hc, hstep⟩ <;> (try simp at hc) <;> (try omega) <;> (try subst_vars))
  | (split at hstep <;> (try simp only [Val.num.injEq, Val.str.injEq] at *) <;> (try subst_vars))
  | (js_run at h; simp only [thenR_thenR] at h)
  | (simp only [thenR_thenR] at h)
  | (have hh := condR_eq_ok h; clear h; rcases hh with ⟨hc, h⟩ | ⟨hc, h⟩ <;> (try simp at hc) <;> (try omega) <;> (try subst_vars))
  | (have hh := optR_eq_ok h; clear h; rcases hh with ⟨_, hc, h⟩ | ⟨hc, h⟩ <;> (try simp at hc) <;> (try omega) <;> (try subst_vars))
  | (have hh := thenR_eq_ok h; clear h; obtain ⟨_, _, hstep, h⟩ := hh))

theorem leaf_fin {kv : List (String × Val)} {sc : Scope} {x : String} (hrel : CtxRel kv sc)
    (hc : ∃ v, (x, v) ∈ kv) :
    ∃ τ, check sc (toTree (.str x)) = some τ ∧
      ((kv.find? (·.1 == x)).map (·.2)).getD .undef = .str (tyStr τ) := by
  have hr := hrel x
  obtain ⟨v, hv⟩ := hc
  have hf : (kv.find? (·.1 == x)).isSome := by
    rw [List.find?_isSome]; exact ⟨(x, v), hv, by simp⟩
  cases hs : sc x with
  | none =>
    rw [hs] at hr
    cases hk : kv.find? (·.1 == x) with
    | none => rw [hk] at hf; cases hf
    | some p => rw [hk] at hr; cases hr
  | some dd =>
    rw [hs] at hr
    refine ⟨tyOf dd, ?_, ?_⟩
    · simp [toTree, check, hs]
    · rw [hr]; rfl

/-- La tabella `operators` di engine.js. -/
def opsL : List (String × String) :=
  [("@member", "sf"), ("@union", "f"), ("and", "bb"), ("or", "bb"), ("imp", "bb"), ("iff", "bb"), ("not", "b"),
   ("in", "ps"), ("eq", "pp"), ("sub", "ss"), ("disj", "ss"), ("same", "ss"), ("open", "s"), ("closed", "s"),
   ("cl", "s"), ("int", "s"), ("neg", "s"), ("meet", "ss"), ("join", "ss"), ("sing", "p")]

def retL : List (String × String) :=
  [("@union", "s"), ("cl", "s"), ("int", "s"), ("neg", "s"), ("meet", "s"), ("join", "s"), ("sing", "s")]

def strs (l : List (String × String)) : List (String × Val) := l.map (fun p => (p.1, .str p.2))

theorem k_operators_run (s : St) : k_operators s = .ok (.obj (strs opsL), s) := Eq.trans rfl rfl
theorem k_ret_run (s : St) : k_ret s = .ok (.obj (strs retL), s) := Eq.trans rfl rfl

theorem quant_run (op : String) (args : List Val) (s : St) :
    ValidateJs.quant (.arr (.str op :: args)) s = .ok (.bool (decide ("all" = op) || decide ("ex" = op)), s) := by
  simp only [ValidateJs.quant]; js_run
  by_cases h1 : "all" = op <;> by_cases h2 : "ex" = op <;> simp [h1, h2]

theorem hasOwn_ops_false {op : String} (h : op ∉ opsL.map (·.1)) (s : St) :
    hasOwn (.obj (strs opsL)) (.str op) s = .ok (false, s) := by
  simp only [hasOwn_str]
  congr
  simp only [List.any_eq_false, strs, List.mem_map, beq_iff_eq]
  rintro _ ⟨p, hp, rfl⟩ rfl
  exact h (List.mem_map_of_mem hp)

theorem ops_mem {op : String} (h : ∃ x, (op, x) ∈ strs opsL) : op ∈ opsL.map (·.1) := by
  obtain ⟨x, hx⟩ := h
  simp only [strs, List.mem_map] at hx
  obtain ⟨p, hp, he⟩ := hx
  simp only [Prod.mk.injEq] at he
  exact List.mem_map.2 ⟨p, hp, he.1⟩

def tyStrs : List Ty → String
  | [] => ""
  | τ :: τs => tyStr τ ++ tyStrs τs

def tyChar : Ty → Char | .p => 'p' | .s => 's' | .f => 'f' | .b => 'b'

theorem tyStrs_data (τs : List Ty) : (tyStrs τs).data = τs.map tyChar := by
  induction τs with
  | nil => rfl
  | cons τ τs ih => cases τ <;> simp [tyStrs, tyStr, ih, tyChar]

theorem tyChar_inj {a b : Ty} (h : tyChar a = tyChar b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [tyChar] at h)

theorem map_tyChar_inj : ∀ {τs σs : List Ty}, τs.map tyChar = σs.map tyChar → τs = σs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | τ :: τs, σ :: σs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [tyChar_inj h.1, map_tyChar_inj h.2]

theorem tyStrs_inj {τs σs : List Ty} (h : tyStrs τs = tyStrs σs) : τs = σs := by
  have hd := congrArg String.data h
  rw [tyStrs_data, tyStrs_data] at hd
  exact map_tyChar_inj hd

/-- Relazione elemento per elemento fra due liste. -/
inductive All2 {α β} (r : α → β → Prop) : List α → List β → Prop
  | nil : All2 r [] []
  | cons {a b as bs} : r a b → All2 r as bs → All2 r (a :: as) (b :: bs)

theorem joinPart_str (x : String) (s : St) : joinPart (.str x) s = .ok (x, s) := Eq.trans rfl rfl

theorem joinWith_tys (τs : List Ty) : joinWith "" (τs.map tyStr) = tyStrs τs := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    cases τs with
    | nil => simp [joinWith, tyStrs]
    | cons σ σs => simp only [List.map_cons, joinWith, String.append_empty] at ih ⊢; rw [ih]; rfl

theorem mapM_cons_val {α} {f : Val → M α} (v : Val) (vs : List Val) (s : St) :
    (v :: vs).mapM f s = thenR (f v s) fun w s => thenR (vs.mapM f s) fun ws s => .ok (w :: ws, s) := by
  simp only [List.mapM_cons, bind_run]; run_tac

theorem joinParts (τs : List Ty) (s : St) :
    (τs.map (fun τ => Val.str (tyStr τ))).mapM joinPart s = .ok (τs.map tyStr, s) := by
  induction τs generalizing s with
  | nil => rfl
  | cons τ τs ih => simp only [List.map_cons, mapM_cons_val, joinPart_str, thenR_ok, ih]

theorem joinV_tys (τs : List Ty) (s : St) :
    joinV (.arr (τs.map (fun τ => .str (tyStr τ)))) (.str "") s = .ok (.str (tyStrs τs), s) := by
  simp only [joinV, bind_run, joinParts, thenR_ok, joinWith_tys]; rfl

theorem mapM_tys {f : Val → M Val} {sc : Scope}
    (hf : ∀ a s v s', TV a → f a s = .ok (v, s') → ∃ τ, check sc (toTree a) = some τ ∧ v = .str (tyStr τ)) :
    ∀ (args : List Val) s ws s', (∀ v ∈ args, TV v) → args.mapM f s = .ok (ws, s') →
    ∃ τs, ws = τs.map (fun τ => .str (tyStr τ)) ∧ All2 (fun a τ => check sc (toTree a) = some τ) args τs := by
  intro args
  induction args with
  | nil => intro s ws s' _ h; cases h; exact ⟨[], rfl, .nil⟩
  | cons a as ih =>
    intro s ws s' ht h
    rw [mapM_cons_val] at h
    obtain ⟨v, s1, h1, h⟩ := thenR_eq_ok h
    obtain ⟨vs, s2, h2, h⟩ := thenR_eq_ok h
    obtain ⟨rfl, rfl⟩ := ok_inj h
    obtain ⟨τ, hτ, rfl⟩ := hf a s v s1 (ht a (by simp)) h1
    obtain ⟨τs, rfl, hF⟩ := ih s1 vs s2 (fun v hv => ht v (by simp [hv])) h2
    exact ⟨τ :: τs, rfl, .cons hτ hF⟩

def charTy : Char → Ty | 'p' => .p | 's' => .s | 'f' => .f | _ => .b

theorem tyStrs_parse {τs : List Ty} {sig : String} (h : tyStrs τs = sig) : τs = sig.data.map charTy := by
  subst h; rw [tyStrs_data, List.map_map]
  conv => lhs; rw [← List.map_id τs]
  apply List.map_congr_left; intro τ _; cases τ <;> rfl

theorem fin_op {f : Val → M Val} {sc : Scope} {args ws : List Val} {st0 st1 st2 st3 : St} {v : Val} {sig : String}
    (hf : ∀ a s v s', TV a → f a s = .ok (v, s') → ∃ τ, check sc (toTree a) = some τ ∧ v = .str (tyStr τ))
    (hargs : ∀ v ∈ args, TV v) (h1 : args.mapM f st0 = .ok (ws, st1))
    (h2 : joinV (.arr ws) (.str "") st1 = .ok (v, st2)) (h3 : strictEq v (.str sig) st2 = .ok (true, st3)) :
    All2 (fun a τ => check sc (toTree a) = some τ) args (sig.data.map charTy) := by
  obtain ⟨τs, rfl, hA⟩ := mapM_tys hf args st0 ws st1 hargs h1
  rw [joinV_tys] at h2
  obtain ⟨rfl, rfl⟩ := ok_inj h2
  rw [strictEq_str] at h3
  obtain ⟨he, -⟩ := ok_inj h3
  rw [← tyStrs_parse (of_decide_eq_true he)]
  exact hA

theorem ops_mem' {op : String} (h : ∃ x, (op, x) ∈ opsL) : op ∈ opsL.map (·.1) := by
  obtain ⟨x, hx⟩ := h
  exact List.mem_map.2 ⟨(op, x), hx, rfl⟩

/-- Ipotesi induttiva: ogni chiamata di `visit` con carburante `fuel` che termina
restituisce il tipo calcolato da `Validate.check`. -/
def IH (t : Val) (fuel : Nat) : Prop :=
  ∀ a kv sc d st w st', TV a → CtxRel kv sc →
    visit t (.map []) fuel a (.map kv) (.num d) st = .ok (w, st') →
    ∃ τ, check sc (toTree a) = some τ ∧ w = .str (tyStr τ)

/-- Passo induttivo per i quantificatori `all` ed `ex`: non ancora dimostrato,
usato come ipotesi esplicita da `visit_sound` e `validate_sound`. -/
def QuantStep (t : Val) : Prop :=
  ∀ fuel, IH t fuel → ∀ op args kv sc d st w st', (op = "all" ∨ op = "ex") → (∀ v ∈ args, TV v) →
    CtxRel kv sc →
    visit t (.map []) (fuel + 1) (.arr (.str op :: args)) (.map kv) (.num d) st = .ok (w, st') →
    ∃ τ, check sc (toTree (.arr (.str op :: args))) = some τ ∧ w = .str (tyStr τ)

set_option maxHeartbeats 4000000 in
/-- Foglie, operatori sconosciuti e i 20 operatori di `operators` sono dimostrati;
il caso dei quantificatori è l'ipotesi `hQ`. -/
theorem visit_sound (t : Val) (hQ : QuantStep t) (fuel : Nat) : IH t fuel := by
  induction fuel with
  | zero => intro a kv sc d st w st' _ _ h; exact (ok_ne_error h).elim
  | succ fuel ih =>
    intro a kv sc d st w st' ha hrel h
    cases ha with
    | leaf x =>
      rw [visit.eq_2] at h
      have hstep : True := trivial
      repeat' inv1
      exact leaf_fin hrel ‹_›
    | node op args hargs =>
      by_cases hq : op = "all" ∨ op = "ex"
      · exact hQ fuel ih op args kv sc d st w st' hq hargs hrel h
      rw [visit.eq_2] at h
      have hstep : True := trivial
      have hf : ∀ a s v s', TV a → (fun j_z : Val => (do
            let c0 ← pure j_z
            let c1 ← pure (Val.map kv)
            let c2 ← addE (pure (Val.num d)) (lit (Val.num 1))
            visit t (.map []) fuel c0 c1 c2 : M Val)) a s = .ok (v, s') →
          ∃ τ, check sc (toTree a) = some τ ∧ v = .str (tyStr τ) := by
        intro a s v s' ha h
        simp only [bind_run, pure_run, thenR_ok, addE_run, lit_run, add_num] at h
        exact ih _ _ _ _ _ _ _ ha hrel h
      have hq' : (decide ("all" = op) || decide ("ex" = op)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> (intro e; exact hq (by simp [← e]))
      repeat' (first | (simp only [quant_run, hq', k_operators_run, k_ret_run, strs] at h) |
        (simp only [quant_run, hq', k_operators_run, k_ret_run, strs] at hstep) | inv1)
      all_goals
        have hop : op ∈ opsL.map (·.1) := by first | exact ops_mem ‹_› | exact ops_mem' ‹_›
        simp only [opsL, List.map, List.mem_cons, List.not_mem_nil, or_false] at hop
        clear hq hq'
        rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [strs, opsL, retL, List.map, List.find?_cons, List.find?_nil, String.reduceBEq, Option.map_some', Option.map_none', Option.map_some,
          Option.map_none, Option.getD_some, Option.getD_none, toBool_str, toBool_undef, List.drop_one, List.tail_cons,
          String.reduceBNe, Bool.false_eq_true, ite_false, ite_true, condR_true, condR_false, thenR_ok] at *
        repeat' inv1
        all_goals
          have hA := fin_op hf hargs ‹_› ‹_› ‹_›
          simp only [String.data, List.map, charTy] at hA
          repeat' (first | (rcases hA with _ | ⟨h1, hA⟩) | (obtain ⟨⟩ := hA))
          all_goals
            clear ih hf hargs
            first
            | exact ⟨.b, by simp [toTree, check, op1, op2, sig1, sig2, *], rfl⟩
            | exact ⟨.s, by simp [toTree, check, op1, op2, sig1, sig2, *], rfl⟩

theorem ctx_nil : CtxRel [] (fun _ => none) := fun _ => rfl

theorem tyStr_b {τ : Ty} (h : tyStr τ = "b") : τ = .b := by
  cases τ <;> first | rfl | (simp [tyStr] at h)

set_option maxHeartbeats 1000000 in
/-- `validate(t)` estratto da engine.js: se termina senza eccezione su un albero
di simboli, `Validate.check` accetta l'albero come proposizione e il valore è `t`.
Vale sotto l'ipotesi `QuantStep t`. -/
theorem validate_sound (t : Val) (hQ : QuantStep t) (fuel : Nat) (st : St) (r : Val) (st' : St)
    (ht : TV t) (h : validate fuel t .undef st = .ok (r, st')) :
    check (fun _ => none) (toTree t) = some .b ∧ r = t := by
  simp only [validate] at h
  have hstep : True := trivial
  repeat' (first
    | (have hh := visit_sound t hQ fuel _ _ _ _ _ _ _ ht ctx_nil hstep; obtain ⟨τ, hτ, rfl⟩ := hh)
    | inv1)
  all_goals exact ⟨by rw [hτ, tyStr_b hc], rfl⟩

#print axioms visit_sound
#print axioms validate_sound

end MDA.ValidateLink
