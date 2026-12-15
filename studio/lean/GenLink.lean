import ValidateQuant
import ConcreteJs
/-!
P0.4 · generatori della grammatica. `concreteV` è `concrete` di engine.js scritto in Lean;
`concrete_run` dimostra che la funzione estratta (ConcreteJs.lean) restituisce `concreteV`.
`visit_gen` estende `visit_sound` alla Map dei generatori: il tipo restituito è quello
che `Validate.check` assegna all'albero concretizzato.
-/
namespace MDA.GenLink
open MDA.Js MDA.ValidateJs MDA.Validate MDA.Core MDA.ValidateLink

/-- `gens.has(v)` sulla Map dei generatori. -/
def isGen (gl : List (String × Val)) : Val → Bool
  | .str x => gl.any (·.1 == x)
  | _ => false

/-- `['all','ex'].includes(v)`. -/
def isQuantV : Val → Bool
  | .str x => x == "all" || x == "ex"
  | _ => false

mutual
/-- `concrete(t, gens)` di engine.js. -/
def concreteV (gl : List (String × Val)) : Val → Val
  | .arr [] => .arr [.undef]
  | .arr (h :: rest) =>
    match isGen gl h, isQuantV h, rest with
    | true, _, a :: _ => concreteV gl a
    | true, _, [] => .undef
    | false, true, x :: k :: b :: _ => .arr [h, x, k, concreteV gl b]
    | false, true, l => .arr (h :: l ++ [.undef])
    | false, false, l => .arr (h :: concreteL gl l)
  | v => v
def concreteL (gl : List (String × Val)) : List Val → List Val
  | [] => []
  | v :: vs => concreteV gl v :: concreteL gl vs
end

theorem concreteL_map (gl : List (String × Val)) (l : List Val) : concreteL gl l = l.map (concreteV gl) := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [concreteL, ih]

/-- Condizione su `gens` prodotta da `grammar`: nessun generatore si chiama `all` o `ex`. -/
def GensOk (gl : List (String × Val)) : Prop := ∀ p ∈ gl, p.1 ≠ "all" ∧ p.1 ≠ "ex"

theorem gen_not_quant {gl : List (String × Val)} (hg : GensOk gl) {op : String} (hq : op = "all" ∨ op = "ex") :
    isGen gl (.str op) = false := by
  simp only [isGen, List.any_eq_false, beq_iff_eq]
  intro p hp he
  obtain ⟨h1, h2⟩ := hg p hp
  rcases hq with rfl | rfl
  · exact h1 he
  · exact h2 he

theorem toTree_eq_leaf {v : Val} {x : String} (h : toTree v = .leaf x) : v = .str x := by
  unfold toTree at h; split at h <;> first | (cases h; rfl) | cases h

/-- Un albero accettato da `check` è un albero di simboli. -/
theorem check_tv : ∀ (v : Val) (sc : Scope) (τ : Ty), check sc (toTree v) = some τ → TV v
  | .str x, _, _, _ => .leaf x
  | .arr [.str op, a], sc, τ, h => by
    obtain ⟨_, σ, _, ha, _⟩ := check_n1 (by simpa [toTree] using h)
    exact .node op [a] (by intro w hw; simp at hw; rw [hw]; exact check_tv a sc σ ha)
  | .arr [.str op, a, b], sc, τ, h => by
    obtain ⟨_, σ, ρ, _, ha, hb, _⟩ := check_n2 (by simpa [toTree] using h)
    exact .node op [a, b] (by
      intro w hw; simp at hw; rcases hw with hw | hw <;> rw [hw]
      · exact check_tv a sc σ ha
      · exact check_tv b sc ρ hb)
  | .arr [.str op, a, b, c], sc, τ, h => by
    obtain ⟨x, k, d, ha, hb, _, _, _, hc, _⟩ := check_n3 (by simpa [toTree] using h)
    refine .node op [a, b, c] ?_
    intro w hw; simp at hw
    rcases hw with hw | hw | hw <;> rw [hw]
    · rw [toTree_eq_leaf ha]; exact .leaf x
    · rw [toTree_eq_leaf hb]; exact .leaf k
    · exact check_tv c _ _ hc
  | .undef, _, _, h | .null, _, _, h | .bool _, _, _, h | .num _, _, _, h | .obj _, _, _, h | .map _, _, _, h => by
    simp [toTree, check] at h
  | .arr [], _, _, h => by simp [toTree, check] at h
  | .arr [_], _, _, h => by simp [toTree, check] at h
  | .arr (.undef :: _ :: _), _, _, h | .arr (.null :: _ :: _), _, _, h | .arr (.bool _ :: _ :: _), _, _, h
  | .arr (.num _ :: _ :: _), _, _, h | .arr (.arr _ :: _ :: _), _, _, h | .arr (.obj _ :: _ :: _), _, _, h
  | .arr (.map _ :: _ :: _), _, _, h => by
    simp [toTree, check] at h
  | .arr (.str _ :: _ :: _ :: _ :: _ :: _), _, _, h => by simp [toTree, check] at h

theorem concreteV_op {gl : List (String × Val)} {op : String} (args : List Val)
    (h1 : isGen gl (.str op) = false) (h2 : isQuantV (.str op) = false) :
    concreteV gl (.arr (.str op :: args)) = .arr (.str op :: args.map (concreteV gl)) := by
  rw [concreteV.eq_def]; simp only [h1, h2, concreteL_map]

theorem concreteV_gen {gl : List (String × Val)} {op : String} (x : Val) (args : List Val)
    (h1 : isGen gl (.str op) = true) : concreteV gl (.arr (.str op :: x :: args)) = concreteV gl x := by
  rw [concreteV.eq_def]; simp only [h1]

theorem concreteV_quant {gl : List (String × Val)} {op : String} (x k b : Val) (rest : List Val)
    (h1 : isGen gl (.str op) = false) (h2 : isQuantV (.str op) = true) :
    concreteV gl (.arr (.str op :: x :: k :: b :: rest)) = .arr [.str op, x, k, concreteV gl b] := by
  rw [concreteV.eq_def]; simp only [h1, h2]

theorem concreteV_gen_nil {gl : List (String × Val)} {op : String}
    (h1 : isGen gl (.str op) = true) : concreteV gl (.arr [.str op]) = .undef := by
  rw [concreteV.eq_def]; simp only [h1]

theorem concreteV_quant_short {gl : List (String × Val)} {op : String} (l : List Val) (hl : l.length < 3)
    (h1 : isGen gl (.str op) = false) (h2 : isQuantV (.str op) = true) :
    concreteV gl (.arr (.str op :: l)) = .arr (.str op :: l ++ [.undef]) := by
  rw [concreteV.eq_def]; simp only [h1, h2]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hl ⊢ <;> omega





theorem catE_nil_run (s : St) : catE [] s = .ok (.arr [], s) := rfl
theorem catE_one_run (e : M Val) (rest : List (Bool × M Val)) (s : St) :
    catE ((false, e) :: rest) s = thenR (e s) fun v s => thenR (catE rest s) fun r s =>
      match r with | .arr l => .ok (.arr (v :: l), s) | _ => .error .unsupported := by
  rw [catE]; simp only [bind_run, Bool.false_eq_true, ↓reduceIte, pure_run, thenR_ok]
  congr; funext v s; simp only [bind_run, pure_run, thenR_ok]
  generalize catE rest s = c; rcases c with _ | ⟨r, s'⟩ <;> try rfl
  cases r <;> rfl
theorem catE_spread_run (e : M Val) (rest : List (Bool × M Val)) (s : St) :
    catE ((true, e) :: rest) s = thenR (e s) fun v s =>
      match v with
      | .arr pre => thenR (catE rest s) fun r s =>
        (match r with | .arr l => .ok (.arr (pre ++ l), s) | _ => .error .unsupported)
      | _ => .error .unsupported := by
  rw [catE]; simp only [bind_run, ↓reduceIte]
  congr; funext v s; cases v <;> try rfl
  simp only [bind_run, pure_run, thenR_ok]
  generalize catE rest s = c; rcases c with _ | ⟨r, s'⟩ <;> try rfl
  cases r <;> rfl
theorem slice2E_run (x : Val) (i j : Val) (s : St) :
    slice2E (pure x) (lit i) (lit j) s = slice2V x i j s := rfl
theorem slice2V_03 (l : List Val) (s : St) : slice2V (.arr l) (.num 0) (.num 3) s = .ok (.arr (l.take 3), s) := rfl
theorem sliceV_1 (l : List Val) (s : St) : sliceV (.arr l) (.num 1) s = .ok (.arr (l.drop 1), s) := rfl


theorem cquant_run (op : String) (args : List Val) (s : St) :
    ConcreteJs.quant (.arr (.str op :: args)) s = .ok (.bool (decide ("all" = op) || decide ("ex" = op)), s) := by
  simp only [ConcreteJs.quant]; js_run
  by_cases h1 : "all" = op <;> by_cases h2 : "ex" = op <;> simp [h1, h2]

theorem get_arr_1 (l : List Val) (s : St) : Js.get (.arr l) (.num 1) s = .ok (l.getD 1 .undef, s) := by simp [Js.get]
theorem get_arr_3 (l : List Val) (s : St) : Js.get (.arr l) (.num 3) s = .ok (l.getD 3 .undef, s) := by simp [Js.get]

set_option hygiene false in
macro "crun" : tactic => `(tactic| simp only [isArray, Bool.not_true, Bool.not_false, condR_true, condR_false, optR_some, optR_none,
  thenR_ok, get_arr_1, get_arr_3, get_arr_zero, cquant_run, slice2E_run, slice2V_03, sliceE_run, sliceV_1, lit_run, pure_run,
  bind_run, getE_run, mapArrE_run, mapArr_arr, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, catE_one_run,
  catE_spread_run, catE_nil_run, mapHas_str, List.drop_one, List.tail_cons] at h)

theorem concrete_mapM (gl : List (String × Val)) (n : Nat)
    (ih : ∀ (t r : Val) (st st' : St), TV t ∨ t = .undef → ConcreteJs.concrete n t (.map gl) st = .ok (r, st') →
      r = concreteV gl t) :
    ∀ (args : List Val), (∀ v ∈ args, TV v) → ∀ s ws s',
      (args.mapM (fun j_v => (do
        let c0 ← pure j_v
        let c1 ← pure (Val.map gl)
        ConcreteJs.concrete n c0 c1 : M Val)) : M (List Val)) s = .ok (ws, s') → ws = args.map (concreteV gl) := by
  intro args
  induction args with
  | nil => intro _ s ws s' h; cases h; rfl
  | cons a as iha =>
    intro ht s ws s' h
    rw [mapM_cons_val] at h
    obtain ⟨v, s1, h1, h⟩ := thenR_eq_ok h
    obtain ⟨vs, s2, h2, h⟩ := thenR_eq_ok h
    obtain ⟨rfl, rfl⟩ := ok_inj h
    simp only [bind_run, pure_run, thenR_ok] at h1
    rw [ih _ _ _ _ (Or.inl (ht a (by simp))) h1, iha (fun v hv => ht v (by simp [hv])) s1 vs s2 h2]; rfl

theorem concrete_run (gl : List (String × Val)) : ∀ fuel t r st st', (TV t ∨ t = .undef) →
    ConcreteJs.concrete fuel t (.map gl) st = .ok (r, st') → r = concreteV gl t := by
  intro fuel
  induction fuel with
  | zero => intro t r st st' _ h; exact (ok_ne_error h).elim
  | succ n ih =>
    intro t r st st' ht h
    rw [ConcreteJs.concrete.eq_2] at h
    rcases ht with ht | rfl
    · cases ht with
      | leaf x => js_run at h; crun; exact (ok_inj h).1.symm
      | node op args hargs =>
        js_run at h
        by_cases hgen : (gl.any fun x => x.fst == op) = true
        · crun; simp only [hgen, condR_true, thenR_thenR] at h
          obtain ⟨a, s1, hc, h⟩ := thenR_eq_ok h
          simp only [thenR_ok, optR_some] at h
          obtain ⟨rfl, -⟩ := ok_inj h
          rcases args with _ | ⟨x, rest⟩
          · rw [ih _ _ _ _ (Or.inr rfl) hc, concreteV_gen_nil hgen]; rfl
          · rw [ih _ _ _ _ (Or.inl (hargs x (by simp))) hc, concreteV_gen x rest hgen]
        · rw [Bool.not_eq_true] at hgen
          crun; simp only [hgen, condR_false, thenR_ok, optR_none, Js.toBool] at h
          by_cases hq : (decide ("all" = op) || decide ("ex" = op)) = true
          · simp only [hq, condR_true, thenR_thenR] at h
            obtain ⟨a, s1, hc, h⟩ := thenR_eq_ok h
            simp only [thenR_ok, optR_some] at h
            obtain ⟨rfl, -⟩ := ok_inj h
            have h2 : isQuantV (.str op) = true := by
              simp only [isQuantV, Bool.or_eq_true, beq_iff_eq]
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hq; rcases hq with e | e <;> simp [← e]
            rcases args with _ | ⟨x, _ | ⟨k, _ | ⟨b, rest⟩⟩⟩
            all_goals simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil] at hc
            all_goals first
              | (rw [ih _ _ _ _ (Or.inl (hargs b (by simp))) hc, concreteV_quant x k b rest hgen h2]; rfl)
              | (rw [ih _ _ _ _ (Or.inr rfl) hc, concreteV_quant_short _ (by simp) hgen h2]; rfl)
          · rw [Bool.not_eq_true] at hq
            simp only [hq, condR_false, thenR_ok, optR_none, thenR_thenR] at h
            obtain ⟨ws, s1, hc, h⟩ := thenR_eq_ok h
            simp only [thenR_ok, optR_some, List.append_nil] at h
            obtain ⟨rfl, -⟩ := ok_inj h
            have h2 : isQuantV (.str op) = false := by
              simp only [isQuantV, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hq
              exact ⟨fun e => hq.1 e.symm, fun e => hq.2 e.symm⟩
            rw [concreteV_op args hgen h2, concrete_mapM gl n ih args hargs _ _ _ hc]
    · js_run at h; crun; exact (ok_inj h).1.symm



def IHG (t : Val) (gl : List (String × Val)) (fuel : Nat) : Prop :=
  ∀ a kv sc d st w st', TV a → CtxRel kv sc →
    visit t (.map gl) fuel a (.map kv) (.num d) st = .ok (w, st') →
    ∃ τ, check sc (toTree (concreteV gl a)) = some τ ∧ w = .str (tyStr τ)

theorem strictEq_str_eq {a : String} {v : Val} {s s' : St} (h : strictEq (.str a) v s = .ok (true, s')) :
    v = .str a := by
  cases v <;> simp_all [strictEq, prim]

theorem mapM_tysG {f : Val → M Val} {sc : Scope} {g : Val → Val}
    (hf : ∀ a s v s', TV a → f a s = .ok (v, s') → ∃ τ, check sc (toTree (g a)) = some τ ∧ v = .str (tyStr τ)) :
    ∀ (args : List Val) s ws s', (∀ v ∈ args, TV v) → args.mapM f s = .ok (ws, s') →
    ∃ τs, ws = τs.map (fun τ => .str (tyStr τ)) ∧ All2 (fun a τ => check sc (toTree (g a)) = some τ) args τs := by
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

theorem fin_opG {f : Val → M Val} {sc : Scope} {g : Val → Val} {args ws : List Val} {st0 st1 st2 st3 : St} {v : Val} {sig : String}
    (hf : ∀ a s v s', TV a → f a s = .ok (v, s') → ∃ τ, check sc (toTree (g a)) = some τ ∧ v = .str (tyStr τ))
    (hargs : ∀ v ∈ args, TV v) (h1 : args.mapM f st0 = .ok (ws, st1))
    (h2 : joinV (.arr ws) (.str "") st1 = .ok (v, st2)) (h3 : strictEq v (.str sig) st2 = .ok (true, st3)) :
    All2 (fun a τ => check sc (toTree (g a)) = some τ) args (sig.data.map charTy) := by
  obtain ⟨τs, rfl, hA⟩ := mapM_tysG hf args st0 ws st1 hargs h1
  rw [joinV_tys] at h2
  obtain ⟨rfl, rfl⟩ := ok_inj h2
  rw [strictEq_str] at h3
  obtain ⟨he, -⟩ := ok_inj h3
  rw [← tyStrs_parse (of_decide_eq_true he)]
  exact hA


/-- Passo induttivo per `all` ed `ex` con i generatori: dimostrato in GenQuant.lean. -/
def QuantStepG (t : Val) (gl : List (String × Val)) : Prop :=
  ∀ fuel, IHG t gl fuel → ∀ op args kv sc d st w st', (op = "all" ∨ op = "ex") → (∀ v ∈ args, TV v) →
    CtxRel kv sc →
    visit t (.map gl) (fuel + 1) (.arr (.str op :: args)) (.map kv) (.num d) st = .ok (w, st') →
    ∃ τ, check sc (toTree (concreteV gl (.arr (.str op :: args)))) = some τ ∧ w = .str (tyStr τ)

set_option maxHeartbeats 4000000 in
/-- Ogni chiamata di `visit` estratto con la Map dei generatori che termina restituisce il tipo
che `Validate.check` assegna all'albero concretizzato. Il caso dei quantificatori è `hQ`. -/
theorem visit_gen (t : Val) (gl : List (String × Val)) (hQ : QuantStepG t gl) (fuel : Nat) :
    IHG t gl fuel := by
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
      by_cases hgen : (gl.any fun p => p.1 == op) = true
      · have hq' : (decide ("all" = op) || decide ("ex" = op)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> (intro e; exact hq (by simp [← e]))
        rw [visit.eq_2] at h
        have hstep : True := trivial
        rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
        all_goals
          repeat' (first | (simp only [quant_run, hq', hgen] at h) |
            (simp only [quant_run, hq', hgen] at hstep) | inv1)
        all_goals
          obtain ⟨wx, s1, hv, he⟩ := thenR_eq_ok hstep
          obtain ⟨b, s2, hse, hr⟩ := thenR_eq_ok he
          obtain ⟨rfl, -⟩ := ok_inj hr
          obtain ⟨τ, hτ, rfl⟩ := ih _ _ _ _ _ _ _ (hargs x (by simp)) hrel hv
          have hb : b = true := by cases b <;> simp [Js.toBool] at hc ⊢
          subst hb
          refine ⟨τ, ?_, strictEq_str_eq hse⟩
          rw [concreteV_gen x [] hgen]; exact hτ
      rw [Bool.not_eq_true] at hgen
      have hcv : concreteV gl (.arr (.str op :: args)) = .arr (.str op :: args.map (concreteV gl)) := by
        have h1 : isGen gl (.str op) = false := hgen
        have h2 : isQuantV (.str op) = false := by
          simp only [isQuantV, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> (intro e; exact hq (by simp [e]))
        exact concreteV_op args h1 h2
      rw [hcv]
      rw [visit.eq_2] at h
      have hstep : True := trivial
      have hf : ∀ a s v s', TV a → (fun j_z : Val => (do
            let c0 ← pure j_z
            let c1 ← pure (Val.map kv)
            let c2 ← addE (pure (Val.num d)) (lit (Val.num 1))
            visit t (.map gl) fuel c0 c1 c2 : M Val)) a s = .ok (v, s') →
          ∃ τ, check sc (toTree (concreteV gl a)) = some τ ∧ v = .str (tyStr τ) := by
        intro a s v s' ha h
        simp only [bind_run, pure_run, thenR_ok, addE_run, lit_run, add_num] at h
        exact ih _ _ _ _ _ _ _ ha hrel h
      have hq' : (decide ("all" = op) || decide ("ex" = op)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> (intro e; exact hq (by simp [← e]))
      repeat' (first | (simp only [quant_run, hq', hgen, k_operators_run, k_ret_run, strs] at h) |
        (simp only [quant_run, hq', hgen, k_operators_run, k_ret_run, strs] at hstep) | inv1)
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
          have hA := fin_opG hf hargs ‹_› ‹_› ‹_›
          simp only [String.data, List.map, charTy] at hA
          repeat' (first | (rcases hA with _ | ⟨h1, hA⟩) | (obtain ⟨⟩ := hA))
          all_goals
            clear ih hf hargs
            first
            | exact ⟨.b, by simp [toTree, check, op1, op2, sig1, sig2, *], rfl⟩
            | exact ⟨.s, by simp [toTree, check, op1, op2, sig1, sig2, *], rfl⟩

#print axioms check_tv
#print axioms concrete_run
#print axioms visit_gen

end MDA.GenLink
