import JsLib
/-!
Regole di esecuzione simbolica per i combinatori di JsLib.

Ogni regola descrive un combinatore applicato a uno stato concreto e si attiva
solo in testa, così `simp only` esegue il programma generato passo per passo
senza espandere i rami non raggiunti. Le regole valgono per qualunque
programma prodotto da extract.js, non per un esempio particolare.
-/
namespace MDA.Js

abbrev R (α) := Except Exc (α × St)

/-- Prosecuzione su un risultato: il valore passa avanti, l'eccezione si propaga. -/
def thenR {α β} (r : R α) (k : α → St → R β) : R β :=
  match r with
  | .ok (a, s) => k a s
  | .error e => .error e

/-- `simp` riscrive solo il risultato, non la prosecuzione: i rami non raggiunti restano chiusi. -/
@[congr] theorem thenR_congr {α β} {r r' : R α} (h : r = r') (k : α → St → R β) : thenR r k = thenR r' k := by
  rw [h]

/-- Scelta pigra: `simp` valuta la condizione e apre solo il ramo scelto. -/
def condR {α} (c : Bool) (a b : R α) : R α := if c then a else b
@[congr] theorem condR_congr {α} {c c' : Bool} (h : c = c') (a b : R α) : condR c a b = condR c' a b := by rw [h]
@[simp] theorem condR_true {α} (a b : R α) : condR true a b = a := Eq.trans rfl rfl
@[simp] theorem condR_false {α} (a b : R α) : condR false a b = b := Eq.trans rfl rfl

/-- Analisi pigra di un risultato `Option`. -/
def optR {β} (r : Option Val) (f : Val → R β) (b : R β) : R β := match r with | some v => f v | none => b
@[congr] theorem optR_congr {β} {r r' : Option Val} (h : r = r') (f : Val → R β) (b : R β) :
    optR r f b = optR r' f b := by rw [h]
@[simp] theorem optR_some {β} (v : Val) (f : Val → R β) (b : R β) : optR (some v) f b = f v := Eq.trans rfl rfl
@[simp] theorem optR_none {β} (f : Val → R β) (b : R β) : optR none f b = b := Eq.trans rfl rfl

@[simp] theorem thenR_ok {α β} (a : α) (s : St) (k : α → St → R β) : thenR (.ok (a, s)) k = k a s := Eq.trans rfl rfl
@[simp] theorem thenR_error {α β} (e : Exc) (k : α → St → R β) : thenR (.error e) k = .error e := Eq.trans rfl rfl

theorem bind_run {α β} (x : M α) (f : α → M β) (s : St) : (x >>= f) s = thenR (x s) f := by
  show (StateT.bind x f) s = _
  simp only [StateT.bind, thenR]; cases x s <;> rfl

/-- Esegue le `bind` annidate sotto le prosecuzioni. -/
macro "run_tac" : tactic => `(tactic| (repeat (first | rfl | (congr 1; funext _ _; simp only [bind_run]))))

@[simp] theorem pure_run {α} (a : α) (s : St) : (pure a : M α) s = .ok (a, s) := Eq.trans rfl rfl
@[simp] theorem throwE_run {α} (e : Exc) (s : St) : (throwE e : M α) s = .error e := Eq.trans rfl rfl
@[simp] theorem lit_run (v : Val) (s : St) : lit v s = .ok (v, s) := Eq.trans rfl rfl
@[simp] theorem skip_run (s : St) : skip s = .ok (none, s) := Eq.trans rfl rfl

@[simp] theorem seq_run (a b : Stmt) (s : St) :
    seq a b s = thenR (a s) fun r s => optR r (fun v => .ok (some v, s)) (b s) := by
  simp only [seq, bind_run]; congr; funext r s; cases r <;> rfl

@[simp] theorem ret_run (e : M Val) (s : St) : ret e s = thenR (e s) fun v s => .ok (some v, s) := by
  show (StateT.map some e) s = _
  simp only [StateT.map, thenR]; cases e s <;> rfl

@[simp] theorem exprS_run (e : M Val) (s : St) : exprS e s = thenR (e s) fun _ s => .ok (none, s) := by
  show (StateT.bind e fun _ => pure none) s = _
  simp only [StateT.bind, thenR]; cases e s <;> rfl

@[simp] theorem letS_run (e : M Val) (k : Val → Stmt) (s : St) : letS e k s = thenR (e s) k := bind_run _ _ _

@[simp] theorem ifS_run (c : M Val) (t e : Stmt) (s : St) :
    ifS c t e s = thenR (c s) fun v s => condR (toBool v) (t s) (e s) := by
  simp only [ifS, bind_run, condR]; congr; funext v s; split <;> rfl

@[simp] theorem body_run (b : Stmt) (s : St) :
    body b s = thenR (b s) fun r s => optR r (fun v => .ok (v, s)) (.ok (.undef, s)) := by
  simp only [body, bind_run]; congr; funext r s; cases r <;> rfl

@[simp] theorem notE_run (a : M Val) (s : St) : notE a s = thenR (a s) fun v s => .ok (.bool !(toBool v), s) := by
  simp only [notE, bind_run]; rfl

@[simp] theorem andE_run (a b : M Val) (s : St) :
    andE a b s = thenR (a s) fun u s => condR (toBool u) (b s) (.ok (u, s)) := by
  simp only [andE, bind_run, condR]; congr; funext u s; split <;> rfl

@[simp] theorem orE_run (a b : M Val) (s : St) :
    orE a b s = thenR (a s) fun u s => condR (toBool u) (.ok (u, s)) (b s) := by
  simp only [orE, bind_run, condR]; congr; funext u s; split <;> rfl

@[simp] theorem eqE_run (a b : M Val) (s : St) :
    eqE a b s = thenR (a s) fun x s => thenR (b s) fun y s => thenR (strictEq x y s) fun r s => .ok (.bool r, s) := by
  simp only [eqE, bind_run]; run_tac

@[simp] theorem neE_run (a b : M Val) (s : St) :
    neE a b s = thenR (a s) fun x s => thenR (b s) fun y s => thenR (strictEq x y s) fun r s => .ok (.bool !r, s) := by
  simp only [neE, bind_run]; run_tac

@[simp] theorem binE_run (f : Val → Val → M Val) (a b : M Val) (s : St) :
    binE f a b s = thenR (a s) fun x s => thenR (b s) fun y s => f x y s := by
  simp only [binE, bind_run]; run_tac

@[simp] theorem unE_run (f : Val → M Val) (a : M Val) (s : St) : unE f a s = thenR (a s) f := bind_run _ _ _

@[simp] theorem typeofE_run (a : M Val) (s : St) : typeofE a s = thenR (a s) fun v s => .ok (.str (typeOf v), s) := by
  simp only [typeofE, bind_run]; rfl

@[simp] theorem getE_run (o k : M Val) (s : St) :
    getE o k s = thenR (o s) fun x s => thenR (k s) fun y s => get x y s := by
  simp only [getE, bind_run]; run_tac

@[simp] theorem boolE_run (a : M Val) (s : St) : boolE a s = thenR (a s) fun v s => .ok (.bool (toBool v), s) := by
  simp only [boolE, bind_run]; rfl

@[simp] theorem isArrayE_run (a : M Val) (s : St) : isArrayE a s = thenR (a s) fun v s => .ok (.bool (isArray v), s) := by
  simp only [isArrayE, bind_run]; rfl

@[simp] theorem includesE_run (xs v : M Val) (s : St) :
    includesE xs v s = thenR (xs s) fun l s => thenR (v s) fun w s => thenR (includes l w s) fun b s => .ok (.bool b, s) := by
  simp only [includesE, bind_run]; run_tac

@[simp] theorem mapGetE_run (k : M Val) (s : St) : mapGetE k s = thenR (k s) mapGet := bind_run _ _ _

@[simp] theorem mapSetE_run (k v : M Val) (s : St) :
    mapSetE k v s = thenR (k s) fun x s => thenR (v s) fun y s => thenR (mapSet x y s) fun _ s => .ok (.undef, s) := by
  simp only [mapSetE, bind_run]; run_tac

@[simp] theorem decLeftE_run (e : String → Option Val) (l : Int) :
    decLeftE ⟨e, l⟩ = .ok (.num (l - 1), ⟨e, l - 1⟩) := Eq.trans rfl rfl

@[simp] theorem decLeftE_succ (e : String → Option Val) (k : Nat) :
    decLeftE ⟨e, ((k + 1 : Nat) : Int)⟩ = .ok (.num k, ⟨e, k⟩) := by
  rw [decLeftE_run, show ((k + 1 : Nat) : Int) - 1 = k by omega]
@[simp] theorem decLeftE_zero (e : String → Option Val) :
    decLeftE ⟨e, ((0 : Nat) : Int)⟩ = .ok (.num (-1), ⟨e, -1⟩) := Eq.trans rfl rfl
@[simp] theorem natCast_not_neg (k : Nat) : ((k : Int) < 0) = False := by
  simp only [eq_iff_iff, iff_false, Int.not_lt]; exact Int.ofNat_nonneg k
@[simp] theorem neg_one_neg : ((-1 : Int) < 0) = True := by decide

@[simp] theorem resetEnv_skip_run (s : St) :
    (resetEnv *> skip) s = .ok (none, { s with env := fun _ => none }) := Eq.trans rfl rfl

@[simp] theorem ltE_num_run (a b : M Val) (s : St) :
    ltE a b s = thenR (a s) fun x s => thenR (b s) fun y s =>
      match x, y with
      | .num x, .num y => .ok (.bool (decide (x < y)), s)
      | _, _ => .error .unsupported := by
  simp only [ltE, bind_run]; congr; funext x s; simp only [bind_run]; congr; funext y s
  cases x <;> cases y <;> rfl

@[simp] theorem arrE_run (es : List (M Val)) (s : St) :
    arrE es s = thenR (es.mapM id s) fun l s => .ok (.arr l, s) := by
  show (StateT.map Val.arr (es.mapM id)) s = _
  simp only [StateT.map, thenR]; cases es.mapM id s <;> rfl

@[simp] theorem mapM_nil_run (s : St) : ([] : List (M Val)).mapM id s = .ok ([], s) := Eq.trans rfl rfl
@[simp] theorem mapM_cons_run (e : M Val) (es : List (M Val)) (s : St) :
    (e :: es).mapM id s = thenR (e s) fun v s => thenR (es.mapM id s) fun l s => .ok (v :: l, s) := by
  simp only [List.mapM_cons, bind_run, id]; run_tac

@[simp] theorem nth_run (l : List Val) (i : Nat) (s : St) : nth (.arr l) i s = .ok (l.getD i .undef, s) := Eq.trans rfl rfl

/-! ## Valori -/

@[simp] theorem strictEq_str (a b : String) (s : St) : strictEq (.str a) (.str b) s = .ok (decide (a = b), s) := by
  by_cases h : a = b <;> simp [strictEq, prim, h]
@[simp] theorem strictEq_num (a b : Int) (s : St) : strictEq (.num a) (.num b) s = .ok (decide (a = b), s) := by
  by_cases h : a = b <;> simp [strictEq, prim, h]
@[simp] theorem strictEq_bool (a b : Bool) (s : St) : strictEq (.bool a) (.bool b) s = .ok (decide (a = b), s) := by
  cases a <;> cases b <;> simp [strictEq, prim]

@[simp] theorem toBool_bool (b : Bool) : toBool (.bool b) = b := Eq.trans rfl rfl
@[simp] theorem toBool_null : toBool .null = false := Eq.trans rfl rfl
@[simp] theorem toBool_arr (l : List Val) : toBool (.arr l) = true := Eq.trans rfl rfl
@[simp] theorem toBool_num (n : Int) : toBool (.num n) = (n != 0) := Eq.trans rfl rfl
@[simp] theorem typeOf_str (x : String) : typeOf (.str x) = "string" := Eq.trans rfl rfl
@[simp] theorem typeOf_arr (l : List Val) : typeOf (.arr l) = "object" := Eq.trans rfl rfl
@[simp] theorem isArray_arr (l : List Val) : isArray (.arr l) = true := Eq.trans rfl rfl

@[simp] theorem includes_nil (v : Val) (s : St) : includes (.arr []) v s = .ok (false, s) := Eq.trans rfl rfl
@[simp] theorem includes_cons (w : Val) (l : List Val) (v : Val) (s : St) :
    includes (.arr (w :: l)) v s = thenR (strictEq w v s) fun b s => condR b (.ok (true, s)) (includes (.arr l) v s) := by
  simp only [includes, List.anyM, bind_run, condR]; congr; funext b s; cases b <;> rfl

@[simp] theorem mapGet_str (x : String) (s : St) : mapGet (.str x) s = .ok ((s.env x).getD .undef, s) := Eq.trans rfl rfl
@[simp] theorem mapSet_str (x : String) (v : Val) (s : St) :
    mapSet (.str x) v s = .ok ((), { s with env := fun y => if y = x then some v else s.env y }) := Eq.trans rfl rfl

@[simp] theorem get_arr_num (l : List Val) (i : Nat) (s : St) :
    get (.arr l) (.num (i : Int)) s = .ok (l.getD i .undef, s) := by
  simp [get]
@[simp] theorem get_arr_zero (l : List Val) (s : St) : get (.arr l) (.num 0) s = .ok (l.getD 0 .undef, s) :=
  get_arr_num l 0 s

@[simp] theorem get_obj (fs : List (String × Val)) (k : String) (s : St) :
    get (.obj fs) (.str k) s = .ok (((fs.find? (·.1 == k)).map (·.2)).getD .undef, s) := Eq.trans rfl rfl


/-! ## Combinatori di validate e parse -/

@[simp] theorem condE_run (c a b : M Val) (s : St) :
    condE c a b s = thenR (c s) fun v s => condR (toBool v) (a s) (b s) := by
  simp only [condE, bind_run, condR]; congr; funext v s; split <;> rfl
@[simp] theorem isUndefE_run (a : M Val) (s : St) :
    isUndefE a s = thenR (a s) fun v s => .ok (.bool (match v with | .undef => true | _ => false), s) := by
  simp only [isUndefE, bind_run]; congr; funext v s; cases v <;> rfl
@[simp] theorem addE_run (a b : M Val) (s : St) :
    addE a b s = thenR (a s) fun x s => thenR (b s) fun y s => add x y s := binE_run _ _ _ _
@[simp] theorem gtE_run (a b : M Val) (s : St) :
    gtE a b s = thenR (a s) fun x s => thenR (b s) fun y s =>
      match x, y with
      | .num x, .num y => .ok (.bool (decide (y < x)), s)
      | _, _ => .error .unsupported := by
  simp only [gtE, bind_run]; congr; funext x s; simp only [bind_run]; congr; funext y s
  cases x <;> cases y <;> rfl
@[simp] theorem mapHasE_run (m k : M Val) (s : St) :
    mapHasE m k s = thenR (m s) fun x s => thenR (k s) fun y s => thenR (mapHas x y s) fun b s => .ok (.bool b, s) := by
  simp only [mapHasE, bind_run]; run_tac
@[simp] theorem mapGetVE_run (m k : M Val) (s : St) :
    mapGetVE m k s = thenR (m s) fun x s => thenR (k s) fun y s => mapGetV x y s := by
  simp only [mapGetVE, bind_run]; run_tac
@[simp] theorem mapSetVE_run (m k v : M Val) (s : St) :
    mapSetVE m k v s = thenR (m s) fun x s => thenR (k s) fun y s => thenR (v s) fun z s => mapSetV x y z s := by
  simp only [mapSetVE, bind_run]; run_tac
@[simp] theorem newMapE_none_run (s : St) : newMapE none s = .ok (.map [], s) := Eq.trans rfl rfl
@[simp] theorem newMapE_some_run (e : M Val) (s : St) :
    newMapE (some e) s = thenR (e s) fun v s => newMap (some v) s := by
  simp only [newMapE, bind_run]
@[simp] theorem hasOwnE_run (o k : M Val) (s : St) :
    hasOwnE o k s = thenR (o s) fun x s => thenR (k s) fun y s => thenR (hasOwn x y s) fun b s => .ok (.bool b, s) := by
  simp only [hasOwnE, bind_run]; run_tac
@[simp] theorem sliceE_run (xs i : M Val) (s : St) :
    sliceE xs i s = thenR (xs s) fun x s => thenR (i s) fun y s => sliceV x y s := by
  simp only [sliceE, bind_run]; run_tac
@[simp] theorem joinE_run (xs sep : M Val) (s : St) :
    joinE xs sep s = thenR (xs s) fun x s => thenR (sep s) fun y s => joinV x y s := by
  simp only [joinE, bind_run]; run_tac
@[simp] theorem mapArrE_run (xs : M Val) (f : Val → M Val) (s : St) :
    mapArrE xs f s = thenR (xs s) fun x s => mapArr x f s := bind_run _ _ _
@[simp] theorem reTestE_run (re : Re) (a : M Val) (s : St) : reTestE re a s = thenR (a s) (reTest re) := bind_run _ _ _

@[simp] theorem newMap_map (kv : List (String × Val)) (s : St) : newMap (some (.map kv)) s = .ok (.map kv, s) :=
  Eq.trans rfl rfl
@[simp] theorem mapHas_str (kv : List (String × Val)) (x : String) (s : St) :
    mapHas (.map kv) (.str x) s = .ok (kv.any (·.1 == x), s) := Eq.trans rfl rfl
@[simp] theorem mapGetV_str (kv : List (String × Val)) (x : String) (s : St) :
    mapGetV (.map kv) (.str x) s = .ok (((kv.find? (·.1 == x)).map (·.2)).getD .undef, s) := Eq.trans rfl rfl
@[simp] theorem mapSetV_str (kv : List (String × Val)) (x : String) (v : Val) (s : St) :
    mapSetV (.map kv) (.str x) v s = .ok (.map ((x, v) :: kv.filter (·.1 != x)), s) := Eq.trans rfl rfl
@[simp] theorem mapHas_nil (k : Val) (s : St) : mapHas (.map []) k s = .ok (false, s) := by
  cases k <;> rfl
@[simp] theorem hasOwn_str (fs : List (String × Val)) (x : String) (s : St) :
    hasOwn (.obj fs) (.str x) s = .ok (fs.any (·.1 == x), s) := Eq.trans rfl rfl
@[simp] theorem sliceV_one (l : List Val) (s : St) : sliceV (.arr l) (.num 1) s = .ok (.arr (l.drop 1), s) :=
  Eq.trans rfl rfl
@[simp] theorem mapArr_arr (l : List Val) (f : Val → M Val) (s : St) :
    mapArr (.arr l) f s = thenR (l.mapM f s) fun r s => .ok (.arr r, s) := by
  show (StateT.map Val.arr (l.mapM f)) s = _
  simp only [StateT.map, thenR]; cases l.mapM f s <;> rfl
@[simp] theorem add_num (x y : Int) (s : St) : add (.num x) (.num y) s = .ok (.num (x + y), s) := Eq.trans rfl rfl
@[simp] theorem typeOf_map (kv : List (String × Val)) : typeOf (.map kv) = "object" := Eq.trans rfl rfl
@[simp] theorem toBool_str (x : String) : toBool (.str x) = (x != "") := Eq.trans rfl rfl
@[simp] theorem toBool_map (kv : List (String × Val)) : toBool (.map kv) = true := Eq.trans rfl rfl
@[simp] theorem toBool_undef : toBool .undef = false := Eq.trans rfl rfl

/-! ## Switch e cicli -/

@[simp] theorem switchS_run (d : M Val) (cases : List (M Val × Stmt)) (dflt : Stmt) (s : St) :
    switchS d cases dflt s = thenR (d s) fun v s => switchS.go dflt v cases s := by
  simp only [switchS, bind_run]

@[simp] theorem go_nil (dflt : Stmt) (v : Val) (s : St) : switchS.go dflt v [] s = dflt s := Eq.trans rfl rfl

@[simp] theorem go_str (dflt : Stmt) (a b : String) (body : Stmt) (cs) (s : St) :
    switchS.go dflt (.str a) ((lit (.str b), body) :: cs) s =
      condR (decide (a = b)) (seq body (switchS.run dflt cs) s) (switchS.go dflt (.str a) cs s) := by
  simp only [switchS.go, bind_run, lit_run, thenR_ok, condR]
  by_cases h : a = b <;> simp [h, strictEq, prim]

@[simp] theorem run_nil (dflt : Stmt) : switchS.run dflt [] = dflt := Eq.trans rfl rfl
@[simp] theorem run_cons (dflt : Stmt) (t : M Val) (b : Stmt) (cs) :
    switchS.run dflt ((t, b) :: cs) = seq b (switchS.run dflt cs) := Eq.trans rfl rfl

@[simp] theorem forOf_run (l : List Val) (f : Val → Stmt) (s : St) :
    forOf (.arr l) f s = forOf.go f l s := Eq.trans rfl rfl
@[simp] theorem forOf_go_nil (f : Val → Stmt) (s : St) : forOf.go f [] s = .ok (none, s) := Eq.trans rfl rfl
@[simp] theorem forOf_go_cons (f : Val → Stmt) (v : Val) (l : List Val) (s : St) :
    forOf.go f (v :: l) s = seq (f v) (forOf.go f l) s := Eq.trans rfl rfl

/-- Un passo di esecuzione simbolica: solo le regole di questo file. -/
macro "js_run" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [bind_run, thenR_ok, thenR_error, pure_run, throwE_run, lit_run, skip_run,
  seq_run, ret_run, exprS_run, letS_run, ifS_run, body_run, notE_run, andE_run, orE_run, eqE_run, neE_run,
  binE_run, unE_run, typeofE_run, getE_run, boolE_run, isArrayE_run, includesE_run, mapGetE_run, mapSetE_run,
  decLeftE_succ, decLeftE_zero, natCast_not_neg, neg_one_neg, condR_true, condR_false, optR_some, optR_none, resetEnv_skip_run, ltE_num_run, arrE_run, mapM_nil_run, mapM_cons_run, nth_run, strictEq_str,
  strictEq_num, strictEq_bool, toBool_bool, toBool_null, toBool_arr, toBool_num, typeOf_str, typeOf_arr, isArray_arr, includes_nil,
  includes_cons, mapGet_str, mapSet_str, get_obj, get_arr_zero,  switchS_run, go_nil, go_str, run_nil, run_cons, forOf_run,
  forOf_go_nil, forOf_go_cons, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.find?_cons,
  decide_true, decide_false, Bool.not_true, Bool.not_false, ↓reduceIte, if_true, if_false, String.reduceEq,
  beq_self_eq_true, Option.map_some, Option.getD_some, Bool.false_eq_true, true_and, false_and, cond_true, cond_false,
  condE_run, isUndefE_run, addE_run, gtE_run, mapHasE_run, mapGetVE_run, mapSetVE_run, newMapE_none_run, newMapE_some_run,
  hasOwnE_run, sliceE_run, joinE_run, mapArrE_run, reTestE_run, newMap_map, mapHas_str, mapGetV_str, mapSetV_str,
  mapHas_nil, hasOwn_str, sliceV_one, mapArr_arr, add_num, typeOf_map, toBool_str, toBool_map, toBool_undef] $(l)?)

#print axioms go_str

end MDA.Js
