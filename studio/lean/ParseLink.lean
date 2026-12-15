import ParseJs
import ValidateQuant
/-!
`parse` estratto da engine.js (ParseJs.lean, generato da extract.js) produce solo
alberi `TV`; con `validate_correct` ogni testo accettato da `parse` e da `validate`
estratti è una proposizione ben tipata e una formula chiusa.

Struttura della prova:
- lemmi di esecuzione per celle con ambito, `x++`, `push`, `while` e spread;
- `loop_parts`: il ciclo di `term` mantiene nella cella `parts` solo alberi `TV`;
- `callFn_tv`: le sette espansioni della tabella `notation` producono alberi `TV`;
- `term_ok`: per induzione sul carburante, `term` restituisce un albero `TV` e lascia
  invariata la cella `parts` del chiamante;
- `parse_tv`, `parse_validate`.
L'inversione `pinv` riusa le regole di ValidateLink; `Js.get` è reso irriducibile
durante l'inversione perché l'unificatore non lo valuti al posto dei lemmi dedicati.
-/
namespace MDA.ParseLink
open MDA.Js MDA.ParseJs MDA.ValidateLink

theorem cellE_run (x : String) (s : St) : cellE x s =
    (match s.env (cellKey x) with | some v => .ok (v, s) | none => .error .unsupported) := Eq.trans rfl rfl

theorem postIncE_run (x : String) (s : St) : postIncE x s =
    (match s.env (cellKey x) with
     | some (.num n) => .ok (.num n, { s with env := fun y => if y = cellKey x then some (.num (n + 1)) else s.env y })
     | _ => .error .unsupported) := Eq.trans rfl rfl

theorem pushE_run (x : String) (v : M Val) (s : St) : pushE x v s =
    thenR (v s) fun w s => thenR (cellE x s) fun c s =>
      (match c with
       | .arr l => .ok (.num (l.length + 1), { s with env := fun y => if y = cellKey x then some (.arr (l ++ [w])) else s.env y })
       | _ => .error .unsupported) := by
  simp only [pushE, bind_run]
  rcases v s with e | ⟨w, s1⟩
  · rfl
  simp only [thenR, bind_run]
  rcases cellE x s1 with e | ⟨c, s2⟩
  · rfl
  cases c <;> first | rfl | (simp only [bind_run, cellSet]; rfl)

theorem scopedS_run (x : String) (init : M Val) (k : Stmt) (s : St) : scopedS x init k s =
    thenR (init s) fun v s1 =>
      thenR (k { s1 with env := fun y => if y = cellKey x then some v else s1.env y }) fun r s2 =>
        .ok (r, { s2 with env := fun y => if y = cellKey x then s1.env (cellKey x) else s2.env y }) := by
  simp only [scopedS, bind_run]
  rcases init s with e | ⟨v, s1⟩
  · rfl
  simp only [thenR, bind_run, cellSet, cellRestore]
  show (thenR (k _) _) = _
  rcases k { s1 with env := fun y => if y = cellKey x then some v else s1.env y } with e | ⟨r, s2⟩ <;> rfl

theorem whileS_inv (I : St → Prop) (c : M Val) (b : Stmt)
    (hc : ∀ s v s', I s → c s = .ok (v, s') → I s')
    (hb : ∀ s r s', I s → b s = .ok (r, s') → I s') :
    ∀ n s r s', I s → whileS c b n s = .ok (r, s') → I s' := by
  intro n
  induction n with
  | zero => intro s r s' _ h; cases h
  | succ n ih =>
    intro s r s' hs h
    simp only [whileS, bind_run] at h
    have hh := thenR_eq_ok h; obtain ⟨v, s1, h1, h⟩ := hh
    have hs1 := hc _ _ _ hs h1
    by_cases hv : toBool v = true
    · simp only [hv, ite_true, bind_run] at h
      have hh := thenR_eq_ok h; obtain ⟨o, s2, h2, h⟩ := hh
      have hs2 := hb _ _ _ hs1 h2
      cases o with
      | some w => cases h; exact hs2
      | none => exact ih _ _ _ hs2 h
    · simp only [hv, Bool.false_eq_true, ite_false] at h
      cases h; exact hs1


def PartsOk (s : St) : Prop := ∃ l, s.env (cellKey "parts") = some (.arr l) ∧ ∀ v ∈ l, TV v

def TermOK (ts s : Val) (n : Nat) : Prop :=
  ∀ d st r st', term ts s n d st = .ok (r, st') → TV r ∧ st'.env (cellKey "parts") = st.env (cellKey "parts")

def C (ts : Val) : M Val :=
  andE (ltE (cellE "at") (getE (pure ts) (lit (.str "length")))) (neE (getE (pure ts) (cellE "at")) (lit (.str ")")))

def B (ts s : Val) (n : Nat) (d : Val) : Stmt :=
  exprS (pushE "parts" ((addE (pure d) (lit (.num 1))) >>= fun c => term ts s n c))

def RO {α} (m : M α) : Prop := ∀ s v s', m s = .ok (v, s') → s' = s

theorem RO_pure {α} (a : α) : RO (pure a : M α) := by intro s v s' h; cases h; rfl
theorem RO_throw {α} (e : Exc) : RO (throwE e : M α) := by intro s v s' h; cases h
theorem RO_lit (v : Val) : RO (lit v) := RO_pure v
theorem RO_cellE (x : String) : RO (cellE x) := by
  intro s v s' h; rw [cellE_run] at h; split at h <;> cases h; rfl
theorem RO_bind {α β} {a : M α} {f : α → M β} (ha : RO a) (hf : ∀ x, RO (f x)) : RO (a >>= f) := by
  intro s v s' h
  rw [bind_run] at h
  have hh := thenR_eq_ok h; obtain ⟨x, s1, h1, h2⟩ := hh
  rw [ha _ _ _ h1] at h2; exact hf _ _ _ _ h2
theorem RO_strictEq (a b : Val) : RO (strictEq a b) := by
  intro s v s' h; unfold strictEq at h
  generalize prim a = pa at h; generalize prim b = pb at h
  rcases pa with _ | p <;> rcases pb with _ | q <;> first | (cases h; rfl) | cases h
theorem RO_get (a b : Val) : RO (Js.get a b) := by
  intro s v s' h; unfold Js.get at h; split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h
theorem RO_getE {a b : M Val} (ha : RO a) (hb : RO b) : RO (getE a b) :=
  RO_bind ha fun _ => RO_bind hb fun _ => RO_get _ _
theorem RO_andE {a b : M Val} (ha : RO a) (hb : RO b) : RO (andE a b) := by
  intro s v s' h
  simp only [andE, bind_run] at h
  have hh := thenR_eq_ok h; obtain ⟨x, s1, h1, h⟩ := hh
  rw [ha _ _ _ h1] at h
  split at h
  · exact hb _ _ _ h
  · cases h; rfl
theorem RO_neE {a b : M Val} (ha : RO a) (hb : RO b) : RO (neE a b) :=
  RO_bind ha fun _ => RO_bind hb fun _ => RO_bind (RO_strictEq _ _) fun _ => RO_pure _
theorem RO_ltE {a b : M Val} (ha : RO a) (hb : RO b) : RO (ltE a b) := by
  intro s v s' h
  simp only [ltE, bind_run] at h
  have hh := thenR_eq_ok h; obtain ⟨x, s1, h1, h⟩ := hh
  rw [bind_run] at h
  have hh := thenR_eq_ok h; obtain ⟨y, s2, h2, h⟩ := hh
  rw [ha _ _ _ h1] at h2; rw [hb _ _ _ h2] at h
  split at h <;> first | (cases h; rfl) | cases h

theorem C_ro (ts : Val) : RO (C ts) :=
  RO_andE (RO_ltE (RO_cellE _) (RO_getE (RO_pure _) (RO_lit _))) (RO_neE (RO_getE (RO_pure _) (RO_cellE _)) (RO_lit _))

theorem RO_add (a b : Val) : RO (add a b) := by
  intro s v s' h; unfold add at h; revert h; split <;> intro h <;> first | (cases h; rfl) | cases h
theorem RO_addE {a b : M Val} (ha : RO a) (hb : RO b) : RO (addE a b) :=
  RO_bind ha fun _ => RO_bind hb fun _ => RO_add _ _

theorem B_parts {ts s : Val} {n : Nat} (ih : TermOK ts s n) (d : Val) :
    ∀ st r st', PartsOk st → B ts s n d st = .ok (r, st') → PartsOk st' := by
  intro st r st' hp h
  obtain ⟨l, hl, htv⟩ := hp
  simp only [B, exprS_run, pushE_run, bind_run] at h
  have hh := thenR_eq_ok h; obtain ⟨x, s1, h1, h⟩ := hh
  cases h
  have hh := thenR_eq_ok h1; obtain ⟨c, s2, h2, h3⟩ := hh
  have hh := thenR_eq_ok h2; obtain ⟨a, s0, h0, h4⟩ := hh
  have e0 := RO_addE (RO_pure _) (RO_lit _) _ _ _ h0; subst e0
  obtain ⟨htc, hs2⟩ := ih _ _ _ _ h4
  have hh := thenR_eq_ok h3; obtain ⟨cv, s4, h6, h7⟩ := hh
  rw [cellE_run, hs2, hl] at h6; cases h6
  cases h7
  refine ⟨l ++ [c], by simp, ?_⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact htv v hv
  · simp at hv; subst hv; exact htc

theorem loop_parts {ts s : Val} {n : Nat} (ih : TermOK ts s n) (d : Val) :
    ∀ st r st', PartsOk st → whileS (C ts) (B ts s n d) n st = .ok (r, st') → PartsOk st' :=
  whileS_inv PartsOk (C ts) (B ts s n d) (fun _ _ _ hs h => (C_ro ts _ _ _ h) ▸ hs) (B_parts ih d) n

def notL : List (String × Val) :=
  [("@limit", .arr [.num 2, .str "λnotation.6"]), ("@nbd", .arr [.num 2, .str "λnotation.5"]),
   ("@adherent", .arr [.num 2, .str "λnotation.4"]), ("@isolated", .arr [.num 1, .str "λnotation.3"]),
   ("@clopen", .arr [.num 1, .str "λnotation.2"]), ("@boundary", .arr [.num 1, .str "λnotation.1"]),
   ("@ext", .arr [.num 1, .str "λnotation.0"])]

theorem k_notation_run (s : St) : k_notation s = .ok (.map notL, s) := by rfl

def notOp (op : String) : Bool := notL.any (·.1 == op)

theorem notOp_cases {op : String} (h : notOp op = true) :
    op = "@limit" ∨ op = "@nbd" ∨ op = "@adherent" ∨ op = "@isolated" ∨ op = "@clopen" ∨
    op = "@boundary" ∨ op = "@ext" := by
  simp [notOp, notL] at h
  rcases h with h | h | h | h | h | h | h <;> simp [h]

def ar (op : String) : Int := if op = "@limit" ∨ op = "@nbd" ∨ op = "@adherent" then 2 else 1
def tg (op : String) : String :=
  if op = "@limit" then "λnotation.6" else if op = "@nbd" then "λnotation.5" else
  if op = "@adherent" then "λnotation.4" else if op = "@isolated" then "λnotation.3" else
  if op = "@clopen" then "λnotation.2" else if op = "@boundary" then "λnotation.1" else "λnotation.0"

theorem mapHas_notL (op : String) (s : St) : mapHas (.map notL) (.str op) s = .ok (notOp op, s) := Eq.trans rfl rfl

theorem mapGetV_notL {op : String} (h : notOp op = true) (s : St) :
    mapGetV (.map notL) (.str op) s = .ok (.arr [.num (ar op), .str (tg op)], s) := by
  rcases notOp_cases h with h | h | h | h | h | h | h <;> subst h <;> rfl

theorem tv_getD {l : List Val} (h : ∀ v ∈ l, TV v) {i : Nat} (hi : i < l.length) : TV (l.getD i .undef) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact h _ (List.getElem_mem hi)

theorem ar_6 : ar "@limit" = 2 := by decide
theorem tg_6 : tg "@limit" = "λnotation.6" := by decide
theorem ar_5 : ar "@nbd" = 2 := by decide
theorem tg_5 : tg "@nbd" = "λnotation.5" := by decide
theorem ar_4 : ar "@adherent" = 2 := by decide
theorem tg_4 : tg "@adherent" = "λnotation.4" := by decide
theorem ar_3 : ar "@isolated" = 1 := by decide
theorem tg_3 : tg "@isolated" = "λnotation.3" := by decide
theorem ar_2 : ar "@clopen" = 1 := by decide
theorem tg_2 : tg "@clopen" = "λnotation.2" := by decide
theorem ar_1 : ar "@boundary" = 1 := by decide
theorem tg_1 : tg "@boundary" = "λnotation.1" := by decide
theorem ar_0 : ar "@ext" = 1 := by decide
theorem tg_0 : tg "@ext" = "λnotation.0" := by decide

theorem callFn_0 (_xs : Val) : callFn (.str "λnotation.0") _xs = (nth _xs 0 >>= fun j_a => arrE [lit (.str "int"), arrE [lit (.str "neg"), pure j_a]]) := rfl
theorem callFn_1 (_xs : Val) : callFn (.str "λnotation.1") _xs = (nth _xs 0 >>= fun j_a => arrE [lit (.str "meet"), arrE [lit (.str "cl"), pure j_a], arrE [lit (.str "cl"), arrE [lit (.str "neg"), pure j_a]]]) := rfl
theorem callFn_2 (_xs : Val) : callFn (.str "λnotation.2") _xs = (nth _xs 0 >>= fun j_a => arrE [lit (.str "and"), arrE [lit (.str "open"), pure j_a], arrE [lit (.str "closed"), pure j_a]]) := rfl
theorem callFn_3 (_xs : Val) : callFn (.str "λnotation.3") _xs = (nth _xs 0 >>= fun j_x => arrE [lit (.str "open"), arrE [lit (.str "sing"), pure j_x]]) := rfl
theorem callFn_4 (_xs : Val) : callFn (.str "λnotation.4") _xs = (nth _xs 0 >>= fun j_x => nth _xs 1 >>= fun j_a => arrE [lit (.str "in"), pure j_x, arrE [lit (.str "cl"), pure j_a]]) := rfl
theorem callFn_5 (_xs : Val) : callFn (.str "λnotation.5") _xs = (nth _xs 0 >>= fun j_x => nth _xs 1 >>= fun j_a => arrE [lit (.str "in"), pure j_x, arrE [lit (.str "int"), pure j_a]]) := rfl
theorem callFn_6 (_xs : Val) : callFn (.str "λnotation.6") _xs = (nth _xs 0 >>= fun j_x => nth _xs 1 >>= fun j_a => arrE [lit (.str "in"), pure j_x, arrE [lit (.str "cl"), arrE [lit (.str "meet"), pure j_a, arrE [lit (.str "neg"), arrE [lit (.str "sing"), pure j_x]]]]]) := rfl

theorem callFn_tv {op : String} {xs : List Val} {s s' : St} {r : Val}
    (h : callFn (.str (tg op)) (.arr xs) s = .ok (r, s')) (hop : notOp op = true)
    (hx : ∀ v ∈ xs, TV v) (hn : (xs.length : Int) = ar op) : TV r ∧ s' = s := by
  rcases notOp_cases hop with e | e | e | e | e | e | e <;> subst e <;>
  · simp only [ar_6, tg_6, ar_5, tg_5, ar_4, tg_4, ar_3, tg_3, ar_2, tg_2, ar_1, tg_1, ar_0, tg_0] at hn h
    have hn' : xs.length = _ := Int.ofNat.inj hn
    have h0 : TV (xs.getD 0 .undef) := tv_getD hx (by omega)
    have h1 : xs.length ≥ 2 → TV (xs.getD 1 .undef) := fun hl => tv_getD hx (by omega)
    simp only [callFn_0, callFn_1, callFn_2, callFn_3, callFn_4, callFn_5, callFn_6] at h
    simp only [bind_run, nth_run, id, thenR_ok, arrE_run, mapM_cons_run, mapM_nil_run, pure_run, lit_run] at h
    cases h
    refine ⟨?_, rfl⟩
    repeat' first | exact h0 | exact (h1 (by omega)) | apply TV.leaf | (apply TV.node; intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> skip)

theorem RO_mapM {α} {f : Val → M α} (hf : ∀ x, RO (f x)) : ∀ l : List Val, RO (l.mapM f) := by
  intro l
  induction l with
  | nil => intro s v s' h; cases h; rfl
  | cons a l ih =>
    intro s v s' h
    simp only [List.mapM_cons, bind_run] at h
    have hh := thenR_eq_ok h; obtain ⟨x, s1, h1, h⟩ := hh
    rw [hf _ _ _ _ h1, bind_run] at h
    have hh := thenR_eq_ok h; obtain ⟨y, s2, h2, h⟩ := hh
    rw [ih _ _ _ h2] at h; cases h; rfl

theorem RO_mapArr (xs : Val) {f : Val → M Val} (hf : ∀ x, RO (f x)) : RO (mapArr xs f) := by
  intro s v s' h
  cases xs with
  | arr l =>
    rw [mapArr_arr] at h
    have hh := thenR_eq_ok h; obtain ⟨x, s1, h1, h⟩ := hh
    rw [RO_mapM hf l _ _ _ h1] at h; cases h; rfl
  | _ => cases h

theorem RO_joinPart (a : Val) : RO (joinPart a) := by
  intro s v s' h; cases a <;> first | (cases h; rfl) | cases h

theorem RO_joinV (a b : Val) : RO (joinV a b) := by
  intro s v s' h; unfold joinV at h
  revert h; split <;> intro h
  · simp only [bind_run] at h
    have hh := thenR_eq_ok h; obtain ⟨x, s1, h1, h⟩ := hh
    rw [RO_mapM RO_joinPart _ _ _ _ h1] at h; cases h; rfl
  · cases h

theorem RO_print : ∀ n t, RO (print n t) := by
  intro n
  induction n with
  | zero => intro t s v s' h; cases h
  | succ n ih =>
    intro t
    show RO (condE _ _ _)
    intro s v s' h
    simp only [condE, bind_run] at h
    have hh := thenR_eq_ok h; obtain ⟨c, s1, h1, h⟩ := hh
    rw [RO_bind (RO_pure t) (fun _ => RO_pure _) _ _ _ h1] at h
    split at h
    · exact RO_addE (RO_addE (RO_lit _) (RO_bind (RO_bind (RO_pure _) fun x => RO_mapArr x (fun y => ih y)) fun _ => RO_bind (RO_lit _) fun _ => RO_joinV _ _)) (RO_lit _) _ _ _ h
    · cases h; rfl

theorem get_arr_int (l : List Val) (n : Int) (s : St) :
    Js.get (.arr l) (.num n) s = .ok (if n < 0 then .undef else l.getD n.toNat .undef, s) := Eq.trans rfl rfl

theorem getTok {lts : List String} {x : String} {s s1 : St} {tok : Val}
    (h : getE (pure (.arr (lts.map .str))) (postIncE x) s = .ok (tok, s1)) :
    (tok = .undef ∨ ∃ y, tok = .str y) ∧
      ∃ n : Int, s1 = { s with env := fun y => if y = cellKey x then some (.num (n + 1)) else s.env y } := by
  rw [getE_run, pure_run, thenR_ok, postIncE_run] at h
  revert h; split <;> intro h
  · rename_i n _
    simp only [thenR_ok] at h
    rw [get_arr_int] at h
    · cases h
      refine ⟨?_, n, rfl⟩
      split
      · exact .inl rfl
      · rcases Nat.lt_or_ge n.toNat lts.length with hi | hi
        · right; refine ⟨lts[n.toNat], ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
        · left; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]; rfl
  · cases h

theorem get_arr_length (l : List Val) (s : St) : Js.get (.arr l) (.str "length") s = .ok (.num l.length, s) := Eq.trans rfl rfl

theorem get_str_length (t : String) (s : St) : Js.get (.str t) (.str "length") s =
    condR (t.any (·.toNat > 0xFFFF)) (.error .unsupported) (.ok (.num t.length, s)) := by
  unfold condR
  by_cases ht : t.any (·.toNat > 0xFFFF) = true
  · rw [if_pos ht]; show (if (t.any fun x => decide (x.toNat > 65535)) = true then (throwE Exc.unsupported : M Val) else pure (Val.num ↑t.length)) s = _; rw [if_pos ht]; rfl
  · rw [if_neg ht]; show (if (t.any fun x => decide (x.toNat > 65535)) = true then (throwE Exc.unsupported : M Val) else pure (Val.num ↑t.length)) s = _; rw [if_neg ht]; rfl

theorem spreadE_run (call : Val → Val → M Val) (f xs : M Val) (s : St) : spreadE call f xs s =
    thenR (f s) fun g s => thenR (xs s) fun l s => (match l with | .arr _ => call g l s | _ => .error .unsupported) := by
  simp only [spreadE, bind_run]
  rcases f s with e | ⟨g, s1⟩
  · rfl
  simp only [thenR, bind_run]
  rcases xs s1 with e | ⟨l, s2⟩
  · rfl
  cases l <;> rfl

theorem cellKey_ne : (cellKey "parts" = cellKey "at") = False := by simp [cellKey]
theorem cellKey_ne' : (cellKey "at" = cellKey "parts") = False := by simp [cellKey]

theorem getE_eq_ok {a b : M Val} {s s' : St} {v : Val} (h : getE a b s = .ok (v, s')) :
    ∃ x s1 y s2, a s = .ok (x, s1) ∧ b s1 = .ok (y, s2) ∧ Js.get x y s2 = .ok (v, s') := by
  rw [getE_run] at h
  have hh := thenR_eq_ok h; obtain ⟨x, s1, h1, h⟩ := hh
  have hh := thenR_eq_ok h; obtain ⟨y, s2, h2, h⟩ := hh
  exact ⟨x, s1, y, s2, h1, h2, h⟩

theorem callFn_ro {op : String} {xs : List Val} {s s' : St} {r : Val}
    (h : callFn (.str (tg op)) (.arr xs) s = .ok (r, s')) (hop : notOp op = true) : s' = s := by
  rcases notOp_cases hop with e | e | e | e | e | e | e <;> subst e <;>
  · simp only [ar_6, tg_6, ar_5, tg_5, ar_4, tg_4, ar_3, tg_3, ar_2, tg_2, ar_1, tg_1, ar_0, tg_0,
      callFn_0, callFn_1, callFn_2, callFn_3, callFn_4, callFn_5, callFn_6] at h
    simp only [bind_run, nth_run, id, thenR_ok, arrE_run, mapM_cons_run, mapM_nil_run, pure_run, lit_run] at h
    cases h; rfl

theorem RO_reTest (re : Re) (v : Val) : RO (reTest re v) := by
  intro s x s' h
  cases v with
  | str t =>
    simp only [reTest, bind_run, bmp] at h
    by_cases ht : t.any (·.toNat > 0xFFFF) = true
    · rw [if_pos ht] at h; cases h
    · rw [if_neg ht] at h; cases h; rfl
  | _ => cases h

theorem scopedS_eq_ok {x : String} {init : M Val} {k : Stmt} {s s' : St} {r : Option Val}
    (h : scopedS x init k s = .ok (r, s')) :
    ∃ v s1 s2, init s = .ok (v, s1) ∧ k { s1 with env := fun y => if y = cellKey x then some v else s1.env y } = .ok (r, s2) ∧
      s' = { s2 with env := fun y => if y = cellKey x then s1.env (cellKey x) else s2.env y } := by
  rw [scopedS_run] at h
  have hh := thenR_eq_ok h; obtain ⟨v, s1, h1, h⟩ := hh
  have hh := thenR_eq_ok h; obtain ⟨r2, s2, h2, h⟩ := hh
  cases h
  exact ⟨v, s1, s2, h1, h2, rfl⟩

theorem getTok' {lts : List String} {n : Int} {s s1 : St} {tok : Val}
    (h : Js.get (.arr (lts.map .str)) (.num n) s = .ok (tok, s1)) : (tok = .undef ∨ ∃ y, tok = .str y) ∧ s1 = s := by
  rw [get_arr_int] at h
  cases h
  refine ⟨?_, rfl⟩
  split
  · exact .inl rfl
  · rcases Nat.lt_or_ge n.toNat lts.length with hi | hi
    · right; refine ⟨lts[n.toNat], ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    · left; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]; rfl

theorem typeOf_string {v : Val} (h : typeOf v = "string") : ∃ x, v = .str x := by
  cases v <;> first | exact ⟨_, rfl⟩ | (simp [typeOf] at h)

theorem parts_init (f : String → Option Val) (l : Int) :
    PartsOk { env := fun y => if y = cellKey "parts" then some (.arr []) else f y, left := l } :=
  ⟨[], by simp, by simp⟩

theorem loop_none {c : M Val} {e : M Val} : ∀ n s r s', whileS c (exprS e) n s = .ok (r, s') → r = none := by
  intro n
  induction n with
  | zero => intro s r s' h; cases h
  | succ n ih =>
    intro s r s' h
    simp only [whileS, bind_run] at h
    have hh := thenR_eq_ok h; obtain ⟨v, s1, h1, h⟩ := hh
    split at h
    · simp only [bind_run] at h
      have hh := thenR_eq_ok h; obtain ⟨o, s2, h2, h⟩ := hh
      rw [exprS_run] at h2
      have hh := thenR_eq_ok h2; obtain ⟨_, _, _, h2⟩ := hh
      cases h2
      exact ih _ _ _ h
    · cases h; rfl

theorem thenR_merge {α β γ} {X : R α} {k1 : α → St → R β} {k : β → St → R γ} {v : β} {s : St} {y : γ × St}
    (h1 : thenR X k1 = .ok (v, s)) (h2 : k v s = .ok y) : thenR (thenR X k1) k = .ok y := by
  rw [h1]; exact h2

macro "pj_run" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [bind_run, thenR_ok, thenR_error, pure_run, throwE_run, lit_run, skip_run,
  seq_run, ret_run, exprS_run, letS_run, ifS_run, body_run, notE_run, andE_run, orE_run, eqE_run, neE_run,
  typeofE_run, isArrayE_run, getE_run, nth_run, strictEq_str, ltE_num_run, arrE_run, mapM_nil_run, mapM_cons_run,
  strictEq_num, strictEq_bool, toBool_bool, toBool_null, toBool_arr, toBool_num, typeOf_str, typeOf_arr,
  get_arr_zero, get_arr_length, get_str_length, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
  decide_true, decide_false, Bool.not_true, Bool.not_false, ↓reduceIte, if_true, if_false, String.reduceEq,
  Bool.false_eq_true, true_and, false_and, cond_true, cond_false, condR_true, condR_false, optR_some, optR_none,
  condE_run, addE_run, gtE_run, mapHasE_run, mapGetVE_run, sliceE_run, sliceV_one, add_num, toBool_str, toBool_undef,
  cellE_run, spreadE_run, k_notation_run, mapHas_notL, cellKey_ne, cellKey_ne', List.reverse_nil, List.reverse_cons, List.nil_append, List.cons_append, List.drop_succ_cons,
  List.drop_zero, binE_run, reTestE_run, List.length_cons, thenR_thenR] $(l)?)

attribute [local irreducible] Js.get

set_option hygiene false in
macro "pinv" : tactic => `(tactic| first
  | contradiction
  | (exact (ok_ne_error h).elim)
  | (exact (ok_ne_error hstep).elim)
  | (have hh := getTok' hstep; clear hstep; obtain ⟨htok, rfl⟩ := hh; rcases htok with rfl | ⟨_, rfl⟩)
  | (have hn := loop_none _ _ _ _ hstep; (try subst hn); (try simp at hn); have hh := loop_parts ih _ _ _ _ (parts_init _ _) hstep; clear hstep; obtain ⟨l, hl, htv⟩ := hh; rcases l with _ | ⟨hd, tl⟩)
  | (have e := callFn_ro hstep (by assumption); subst e; have htree := callFn_tv hstep; clear hstep)
  | (have e := RO_print _ _ _ _ _ hstep; subst e; clear hstep)
  | (have e := RO_reTest _ _ _ _ _ hstep; subst e; clear hstep)
  | (have hh := scopedS_eq_ok hstep; clear hstep; (try (revert h; intro h0)); obtain ⟨_, _, _, hstep, h, rfl⟩ := hh)
  | (have hh := ok_inj hstep; clear hstep; (try simp only [Option.some.injEq, reduceCtorEq, false_and, true_and] at hh) <;> (first | (obtain ⟨rfl, rfl⟩ := hh) | (subst hh) | skip))
  | (have hh := ok_inj h; clear h; (try simp only [Option.some.injEq, reduceCtorEq, false_and, true_and] at hh) <;> (first | (obtain ⟨rfl, rfl⟩ := hh) | (subst hh) | skip))
  | (have hh := typeOf_string hc; clear hc; obtain ⟨_, rfl⟩ := hh)
  | (have hh := thenR_merge hstep h; clear hstep h; revert hh; intro h)
  | (simp only [postIncE_run] at hstep)
  | (simp (disch := assumption) only [mapGetV_notL] at hstep)
  | (simp only [hl] at hstep)
  | (simp only [thenR_thenR] at hstep)
  | (pj_run at hstep)
  | (have hh := condR_eq_ok hstep; clear hstep; rcases hh with ⟨hc, hstep⟩ | ⟨hc, hstep⟩ <;> (try simp at hc) <;> (try omega) <;> (try subst_vars))
  | (have hh := optR_eq_ok hstep; clear hstep; rcases hh with ⟨_, hc, hstep⟩ | ⟨hc, hstep⟩ <;> (try simp at hc) <;> (try subst_vars))
  | (split at hstep <;> (try simp only [Val.num.injEq, Val.str.injEq] at *) <;> (try subst_vars))
  | (have e := RO_get _ _ _ _ _ hstep; subst e; clear hstep)
  | (simp (disch := assumption) only [mapGetV_notL] at h)
  | (simp only [hl] at h)
  | (simp only [thenR_thenR, thenR_condR, thenR_optR] at h)
  | (pj_run at h)
  | (have hh := condR_eq_ok h; clear h; rcases hh with ⟨hc, h⟩ | ⟨hc, h⟩ <;> (try simp at hc) <;> (try omega) <;> (try subst_vars))
  | (have hh := optR_eq_ok h; clear h; rcases hh with ⟨_, hc, h⟩ | ⟨hc, h⟩ <;> (try simp at hc) <;> (try subst_vars))
  | (have hh := thenR_eq_ok h; clear h; obtain ⟨_, _, hstep, h⟩ := hh)
  | (split at h <;> (try simp only [Val.num.injEq, Val.str.injEq] at *) <;> (try subst_vars))
  | ((fail_if_success clear h); revert h0; intro h))

set_option maxHeartbeats 0 in
theorem term_ok (lts : List String) (s : Val) : ∀ n, TermOK (.arr (lts.map .str)) s n := by
  intro n
  induction n with
  | zero => intro d st r st' h; rw [term.eq_1] at h; cases h
  | succ n ih =>
    intro d st r st' h
    rw [term.eq_2] at h
    repeat' pinv
    all_goals refine ⟨?_, by simp [cellKey]⟩
    all_goals first
      | exact TV.leaf _
      | exact TV.node _ _ (fun v hv => htv v (List.mem_cons_of_mem _ hv))
      | exact (htree (by assumption) (fun v hv => htv v (List.mem_cons_of_mem _ hv)) (by assumption)).1

theorem reMatchG_toks {re : Re} {v x : Val} {s s' : St} (h : reMatchG re v s = .ok (x, s')) :
    s' = s ∧ (x = .null ∨ ∃ l : List String, x = .arr (l.map .str)) := by
  cases v with
  | str t =>
    simp only [reMatchG, bind_run, bmp] at h
    by_cases ht : t.any (·.toNat > 0xFFFF) = true
    · rw [if_pos ht] at h; cases h
    · rw [if_neg ht, pure_run, thenR_ok] at h
      generalize matchAll _ _ _ _ = ws at h
      cases ws with
      | nil => cases h; exact ⟨rfl, .inl rfl⟩
      | cons w ws => cases h; exact ⟨rfl, .inr ⟨_, rfl⟩⟩
  | _ => cases h

theorem seqRight_run (a : M Unit) (b : Stmt) (s : St) : (a *> b) s = thenR (a s) fun _ s => b s := by
  show (a >>= fun _ => b) s = _
  rw [bind_run]

theorem cellInit_run (x : String) (v : Val) (s : St) :
    cellInit x v s = .ok ((), { s with env := fun y => if y = cellKey x then some v else s.env y }) := Eq.trans rfl rfl

set_option hygiene false in
macro "pinv0" : tactic => `(tactic| first
  | (have hh := reMatchG_toks hstep; clear hstep; obtain ⟨rfl, rfl | ⟨lts, rfl⟩⟩ := hh)
  | (have hh := term_ok _ _ _ _ _ _ _ hstep; clear hstep; obtain ⟨htv, -⟩ := hh)
  | (have hh := term_ok [] _ _ _ _ _ _ hstep; clear hstep; obtain ⟨htv, -⟩ := hh)
  | (simp only [seqRight_run, cellInit_run, reMatchGE_run] at h)
  | (simp only [reMatchGE_run] at hstep)
  | pinv)

theorem reMatchGE_run (re : Re) (a : M Val) (s : St) : reMatchGE re a s = thenR (a s) (reMatchG re) := bind_run _ _ _

/-- `parse` estratto da engine.js restituisce solo alberi `TV`. -/
theorem parse_tv (fuel : Nat) (x : String) (st : St) (r : Val) (st' : St)
    (h : parse fuel (.str x) st = .ok (r, st')) : TV r := by
  unfold parse at h
  repeat' pinv0
  all_goals assumption

#print axioms parse_tv

/-- Catena testo → `parse` → `validate`: se entrambi terminano senza eccezione,
l'albero è una proposizione ben tipata e la sua traduzione una formula chiusa. -/
theorem parse_validate (f1 f2 : Nat) (x : String) (st st' st2 st2' : St) (t r : Val)
    (hp : parse f1 (.str x) st = .ok (t, st')) (hv : ValidateJs.validate f2 t .undef st2 = .ok (r, st2')) :
    Validate.check (fun _ => none) (toTree t) = some .b ∧ r = t ∧
      ∃ f : Core.Formula, Validate.formula (toTree t) = some f ∧ f.ok (fun _ => none) = true := by
  have ht := parse_tv f1 x st t st' hp
  obtain ⟨hc, hr⟩ := validate_correct t f2 st2 r st2' ht hv
  exact ⟨hc, hr, validate_formula_ok t f2 st2 r st2' ht hv⟩

#print axioms parse_validate

end MDA.ParseLink
