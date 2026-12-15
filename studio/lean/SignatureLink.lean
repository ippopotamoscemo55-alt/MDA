import SignatureJs
import ExtractedScan
/-!
`signature`, annidata in `run` di engine.js ed estratta con il preset `signature`, coincide con il
ciclo Lean `ExtractedScan.run` di Codex sulla stessa lista ordinata di tabelle: stessa stringa,
compresa la coda di `?` scritta da `padEnd` dopo LIMIT, e stessi errori diversi da LIMIT, che non
diventano mai `?`. Limite di visite (LIMIT) ed esaurimento del ricorsore (`fuel` di `decide`) restano
distinti. Fuori dall'estrazione: il contatore statistico `used` (omesso dal preset) e la semantica di
JsLib per `try` (il gestore riparte dallo stato all'ingresso del blocco).
-/namespace MDA.SignatureLink
open MDA.Js

/-- Corpo del ciclo di `signature` sul modello `m`, come lo genera extract.js. -/
def Bd (P c : Val) (d : Val → Val → M Val) (m : Val) : LStmt :=
  tryLimitS (lstmt (exprS (assignE "bits" (addE (cellE "bits") (condE ((pure c) >>= fun a => (pure m) >>= fun b => callOut (d a b)) (lit (.str "1")) (lit (.str "0")))))))
    (lseq (lstmt (exprS (assignE "bits" (padEndE (cellE "bits") (getE (pure P) (lit (.str "length"))) (lit (.str "?")))))) brkS)

theorem signature_unfold (P : Val) (d : Val → Val → M Val) (lf : Nat) (c : Val) :
    SignatureJs.signature P d lf c =
      body (letS (lit (.str "")) fun _cell => seq (cellInit "bits" _cell *> skip) (seq (setLeft (3000000) *> skip)
        (seq (letS (pure P) fun _xs => forOfL _xs (Bd P c d)) (seq skip (ret (cellE "bits")))))) := rfl

def setBits (s : St) (v : Val) : St := { s with env := fun y => if y = cellKey "bits" then some v else s.env y }

theorem bits_set (s : St) (v : Val) : (setBits s v).env (cellKey "bits") = some v := by simp [setBits]

theorem lstmt_run (a : Stmt) (s : St) :
    lstmt a s = thenR (a s) fun o s => .ok ((match o with | some v => Ctl.ret v | none => Ctl.next), s) := by
  show (a >>= fun o => match o with | some v => pure (Ctl.ret v) | none => pure Ctl.next) s = _
  rw [bind_run]; congr; funext o s; cases o <;> rfl
theorem lseq_run (a b : LStmt) (s : St) :
    lseq a b s = thenR (a s) fun c s => match c with | .next => b s | c => .ok (c, s) := by
  show (a >>= fun c => match c with | .next => b | c => pure c) s = _
  rw [bind_run]; congr; funext c s; cases c <;> rfl
theorem brkS_run (s : St) : brkS s = .ok (.brk, s) := rfl
theorem exprS_run' (e : M Val) (s : St) : exprS e s = thenR (e s) fun _ s => .ok (none, s) := by
  show (e >>= fun _ => pure none) s = _; rw [bind_run]; rfl
theorem assignE_run' (x : String) (e : M Val) (s : St) :
    assignE x e s = thenR (e s) fun v s => .ok (v, { s with env := fun y => if y = cellKey x then some v else s.env y }) := by
  show (e >>= fun v => cellSet x v >>= fun _ => pure v) s = _; rw [bind_run]; rfl
theorem condE_run (c a b : M Val) (s : St) :
    condE c a b s = thenR (c s) fun v s => if toBool v = true then a s else b s := by
  show (c >>= fun v => if toBool v = true then a else b) s = _; rw [bind_run]; congr; funext v s; split <;> rfl
theorem addE_run (a b : M Val) (s : St) : addE a b s = thenR (a s) fun x s => thenR (b s) fun y s => add x y s := by
  show (a >>= fun x => b >>= fun y => add x y) s = _; rw [bind_run]; congr; funext x s; rw [bind_run]
theorem cellE_some {x : String} {v : Val} {s : St} (h : s.env (cellKey x) = some v) : cellE x s = Except.ok (v, s) := by
  show (match s.env (cellKey x) with
    | some v => (Except.ok (v, s) : Except Exc (Val × St)) | none => .error .unsupported) = _
  rw [h]
theorem callOut_run (m : M Val) (s : St) : callOut m s = match m { s with env := fun _ => none } with
    | .ok (v, s') => .ok (v, { s' with env := s.env }) | .error e => .error e := rfl
theorem padEndE_run (a b c : M Val) (s : St) :
    padEndE a b c s = thenR (a s) fun x s => thenR (b s) fun y s => thenR (c s) fun z s => padEndV x y z s := by
  show (a >>= fun x => b >>= fun y => c >>= fun z => padEndV x y z) s = _
  rw [bind_run]; congr; funext x s; rw [bind_run]; congr; funext y s; rw [bind_run]
theorem getE_len (l : List Val) (s : St) : getE (pure (.arr l)) (lit (.str "length")) s = .ok (.num l.length, s) := by
  simp [getE_run, Js.get]
theorem tryLimitS_limit (b h : LStmt) (s : St) (hb : b s = .error .limit) : tryLimitS b h s = h s := by
  simp only [tryLimitS, hb]
theorem tryLimitS_ok (b h : LStmt) (s : St) (r) (hb : b s = .ok r) : tryLimitS b h s = .ok r := by
  simp only [tryLimitS, hb]
theorem tryLimitS_err (b h : LStmt) (s : St) (e : Exc) (he : e ≠ .limit) (hb : b s = .error e) : tryLimitS b h s = .error e := by
  simp only [tryLimitS, hb]; cases e <;> simp_all

theorem padEnd_q (x : String) (n : Nat) (s : St) :
    padEndV (.str x) (.num n) (.str "?") s = .ok (.str (x ++ String.mk (List.replicate (n - x.length) '?')), s) := by
  simp only [padEndV]; rfl

/-- Un passo terminato con LIMIT: la coda diventa `?` fino alla lunghezza di `P`, poi `break`. -/
theorem bd_limit (P c : Val) (d : Val → Val → M Val) (m : Val) (l : List Val) (hP : P = .arr l)
    (s : St) (pre : String) (hb : s.env (cellKey "bits") = some (.str pre))
    (h : d c m { s with env := fun _ => none } = .error .limit) :
    Bd P c d m s = .ok (.brk, setBits s (.str (pre ++ String.mk (List.replicate (l.length - pre.length) '?')))) := by
  subst hP
  rw [Bd, tryLimitS_limit]
  · simp only [lseq_run, lstmt_run, exprS_run', assignE_run', padEndE_run, cellE_some hb, getE_len, thenR_ok, lit_run, brkS_run, padEnd_q]
    rfl
    done
  · simp only [lstmt_run, exprS_run', assignE_run', addE_run, cellE_some hb, condE_run, bind_run, pure_run, thenR_ok, callOut_run, h, thenR_error]


theorem bd_ok (P c : Val) (d : Val → Val → M Val) (m : Val) (s : St) (pre : String)
    (hb : s.env (cellKey "bits") = some (.str pre)) (b : Bool) (s1 : St)
    (h : d c m { s with env := fun _ => none } = .ok (.bool b, s1)) :
    Bd P c d m s = .ok (.next, setBits { s1 with env := s.env } (.str (pre ++ if b then "1" else "0"))) := by
  rw [Bd, tryLimitS_ok]
  simp only [lstmt_run, exprS_run', assignE_run', addE_run, cellE_some hb, condE_run, bind_run, pure_run, thenR_ok,
    callOut_run, h, toBool_bool]
  cases b <;> rfl

theorem bd_err (P c : Val) (d : Val → Val → M Val) (m : Val) (s : St) (pre : String)
    (hb : s.env (cellKey "bits") = some (.str pre)) (e : Exc) (he : e ≠ .limit)
    (h : d c m { s with env := fun _ => none } = .error e) : Bd P c d m s = .error e := by
  rw [Bd, tryLimitS_err _ _ _ e he]
  simp only [lstmt_run, exprS_run', assignE_run', addE_run, cellE_some hb, condE_run, bind_run, pure_run, thenR_ok,
    callOut_run, h, thenR_error]

def bitc (b : Bool) : Char := if b then '1' else '0'

/-- Il ciclo di `signature` scritto in Lean su un `decide` qualsiasi, con budget residuo. -/
def scanD (d : Val → Val → M Val) (c : Val) : List Val → Nat → Except Exc (List Char)
  | [], _ => .ok []
  | m :: ms, k =>
    match d c m ⟨fun _ => none, k⟩ with
    | .error .limit => .ok (List.replicate (ms.length + 1) '?')
    | .error e => .error e
    | .ok (.bool b, s) =>
      if s.left < 0 then .error .unsupported
      else (scanD d c ms s.left.toNat).map (fun xs => bitc b :: xs)
    | .ok _ => .error .unsupported

theorem go_cons (b : Val → LStmt) (v : Val) (vs : List Val) (s : St) :
    forOfL.go b (v :: vs) s = thenR (b v s) fun c s => match c with
      | .next => forOfL.go b vs s | .brk => .ok (none, s) | .ret r => .ok (some r, s) := by
  show (b v >>= fun c => match c with | .next => forOfL.go b vs | .brk => pure none | .ret r => pure (some r)) s = _
  rw [bind_run]; congr; funext c s; cases c <;> rfl

theorem str_bit (pre : String) (b : Bool) (xs : List Char) :
    (pre ++ if b then "1" else "0") ++ String.mk xs = pre ++ String.mk (bitc b :: xs) := by
  cases b <;> (apply String.ext; simp [bitc, String.data_append])

theorem len_bit (pre : String) (b : Bool) : (pre ++ if b then "1" else "0").length = pre.length + 1 := by
  cases b <;> simp only [String.length_append] <;> rfl

theorem go_ok (d : Val → Val → M Val) (c P : Val) (l : List Val) (hP : P = .arr l) :
    ∀ (ms : List Val) (k : Nat) (pre : String) (s : St) (cs : List Char),
      s.env (cellKey "bits") = some (.str pre) → s.left = k → pre.length + ms.length = l.length →
      scanD d c ms k = .ok cs →
      ∃ s', forOfL.go (Bd P c d) ms s = .ok (none, s') ∧ s'.env (cellKey "bits") = some (.str (pre ++ String.mk cs)) := by
  intro ms
  induction ms with
  | nil =>
    intro k pre s cs hb _ _ h
    simp only [scanD] at h; cases h
    exact ⟨s, rfl, by rw [hb]; congr; apply String.ext; simp [String.data_append]⟩
  | cons m ms ih =>
    intro k pre s cs hb hk hlen h
    have hs : { s with env := fun _ => none } = (⟨fun _ => none, k⟩ : St) := by cases s; simp_all
    simp only [scanD] at h
    rw [go_cons]
    split at h
    · rename_i hd
      cases h
      rw [bd_limit P c d m l hP s pre hb (by rw [hs]; exact hd)]
      refine ⟨_, rfl, ?_⟩
      rw [bits_set]
      simp only [List.length_cons] at hlen
      have : l.length - pre.length = ms.length + 1 := by omega
      rw [this]
    · rename_i e he hd
      cases h
    · rename_i b s1 hd
      split at h
      · cases h
      · rename_i hneg
        cases hr : scanD d c ms s1.left.toNat with
        | error e => rw [hr] at h; cases h
        | ok xs =>
          rw [hr] at h; cases h
          rw [bd_ok P c d m s pre hb b s1 (by rw [hs]; exact hd)]
          simp only [thenR_ok]
          obtain ⟨s', h1, h2⟩ := ih s1.left.toNat (pre ++ if b then "1" else "0")
            (setBits { s1 with env := s.env } (.str (pre ++ if b then "1" else "0"))) xs (bits_set _ _)
            (by simp only [setBits]; omega)
            (by rw [len_bit]; simp only [List.length_cons] at hlen; omega) hr
          exact ⟨s', h1, by rw [h2, str_bit]⟩
    · cases h

theorem go_err (d : Val → Val → M Val) (c P : Val) (l : List Val) (hP : P = .arr l) (e : Exc) (he : e ≠ .unsupported) :
    ∀ (ms : List Val) (k : Nat) (pre : String) (s : St),
      s.env (cellKey "bits") = some (.str pre) → s.left = k → pre.length + ms.length = l.length →
      scanD d c ms k = .error e → forOfL.go (Bd P c d) ms s = .error e := by
  intro ms
  induction ms with
  | nil => intro k pre s _ _ _ h; simp [scanD] at h
  | cons m ms ih =>
    intro k pre s hb hk hlen h
    have hs : { s with env := fun _ => none } = (⟨fun _ => none, k⟩ : St) := by cases s; simp_all
    simp only [scanD] at h
    rw [go_cons]
    split at h
    · cases h
    · rename_i e' he' hd
      cases h
      rw [bd_err P c d m s pre hb e he' (by rw [hs]; exact hd)]; rfl
    · rename_i b s1 hd
      split at h
      · cases h; exact absurd rfl he
      · rename_i hneg
        cases hr : scanD d c ms s1.left.toNat with
        | ok xs => rw [hr] at h; cases h
        | error e2 =>
          rw [hr] at h; cases h
          rw [bd_ok P c d m s pre hb b s1 (by rw [hs]; exact hd)]
          simp only [thenR_ok]
          exact ih s1.left.toNat (pre ++ if b then "1" else "0")
            (setBits { s1 with env := s.env } (.str (pre ++ if b then "1" else "0"))) (bits_set _ _)
            (by simp only [setBits]; omega) (by rw [len_bit]; simp only [List.length_cons] at hlen; omega) hr
    · cases h; exact absurd rfl he

theorem forOfL_arr (b : Val → LStmt) (l : List Val) : forOfL (.arr l) b = forOfL.go b l := rfl

theorem thenR_assoc {α β γ} (x : R α) (f : α → St → R β) (g : β → St → R γ) :
    thenR (thenR x f) g = thenR x fun a s => thenR (f a s) g := by cases x <;> rfl

theorem init_run (s : St) : (cellInit "bits" (.str "") *> skip) s = .ok (none, setBits s (.str "")) := rfl
theorem setLeft_run (n : Int) (s : St) : (setLeft n *> skip) s = .ok (none, { s with left := n }) := rfl

/-- Stato all'ingresso del ciclo: `bits` vuota e budget nuovo. -/
def st0 (s : St) : St := { setBits s (.str "") with left := 3000000 }

theorem signature_go (P : Val) (d : Val → Val → M Val) (lf : Nat) (c : Val) (l : List Val) (hP : P = .arr l) (s : St) :
    SignatureJs.signature P d lf c s =
      thenR (forOfL.go (Bd P c d) l (st0 s)) fun r s =>
        optR r (fun v => Except.ok (v, s)) (thenR (cellE "bits" s) fun v s => Except.ok (v, s)) := by
  rw [signature_unfold]
  subst hP
  simp only [body_run, letS_run, lit_run, thenR_ok, seq_run, skip_run, ret_run, pure_run, init_run, optR_none,
    setLeft_run, forOfL_arr]
  rw [thenR_assoc]
  congr 1; funext r s'; cases r
  · simp only [optR_none]; rw [thenR_assoc]; rfl
  · rfl

theorem st0_bits (s : St) : (st0 s).env (cellKey "bits") = some (.str "") := by simp [st0, setBits]

/-- `signature` estratta coincide con il ciclo Lean `scanD` quando questo termina: stessa stringa,
compresa la coda di `?` dopo LIMIT. -/
theorem signature_ok (P : Val) (d : Val → Val → M Val) (lf : Nat) (c : Val) (l : List Val) (hP : P = .arr l)
    (s : St) (cs : List Char) (h : scanD d c l 3000000 = .ok cs) :
    ∃ s', SignatureJs.signature P d lf c s = .ok (.str (String.mk cs), s') := by
  obtain ⟨s', h1, h2⟩ := go_ok d c P l hP l 3000000 "" (st0 s) cs (st0_bits s) rfl (by simp) h
  rw [signature_go P d lf c l hP, h1]
  simp only [thenR_ok, optR_none, cellE_some h2]
  exact ⟨s', by congr⟩

/-- Un errore diverso da LIMIT (carburante esaurito, `fail`) si propaga: non diventa mai `?`. -/
theorem signature_err (P : Val) (d : Val → Val → M Val) (lf : Nat) (c : Val) (l : List Val) (hP : P = .arr l)
    (s : St) (e : Exc) (he : e ≠ .unsupported) (h : scanD d c l 3000000 = .error e) :
    SignatureJs.signature P d lf c s = .error e := by
  rw [signature_go P d lf c l hP, go_err d c P l hP e he l 3000000 "" (st0 s) (st0_bits s) rfl (by simp) h]
  rfl

#print axioms signature_ok
#print axioms signature_err


/-! ### Collegamento a `ExtractedScan.run` -/
open MDA.Core MDA.DecideLink in

theorem scanD_extracted (c : Val) (f : Nat) :
    ∀ (ts : List Tables.Tables) (k : Nat),
      scanD (fun a b => DecideJs.decide f a b) c (ts.map DecideLink.encS) k = ExtractedScan.run c f ts k := by
  intro ts
  induction ts with
  | nil => intro k; rfl
  | cons t ts ih =>
    intro k
    simp only [List.map_cons, scanD, ExtractedScan.run, ExtractedScan.call, List.length_map]
    rcases hd : DecideJs.decide f c (DecideLink.encS t) ⟨fun _ => none, ↑k⟩ with e | ⟨v, s⟩
    · cases e <;> rfl
    · cases v <;> try rfl
      simp only [ih]; rfl

/-- La firma estratta da engine.js, con `decide` estratto e la lista di tabelle nell'ordine del
catalogo, coincide con `ExtractedScan.run` quando questo termina. -/
theorem signature_run (ts : List Tables.Tables) (f lf : Nat) (c : Val) (s : St) (cs : List Char)
    (h : ExtractedScan.run c f ts 3000000 = .ok cs) :
    ∃ s', SignatureJs.signature (.arr (ts.map DecideLink.encS)) (fun a b => DecideJs.decide f a b) lf c s =
      .ok (.str (String.mk cs), s') :=
  signature_ok _ _ lf c _ rfl s cs (by rw [scanD_extracted]; exact h)

/-- Ogni errore di `ExtractedScan.run` diverso da `unsupported` è anche l'errore della firma
estratta: in particolare `fuel` (ricorsore esaurito) non diventa mai `?`. -/
theorem signature_run_err (ts : List Tables.Tables) (f lf : Nat) (c : Val) (s : St) (e : Exc)
    (he : e ≠ .unsupported) (h : ExtractedScan.run c f ts 3000000 = .error e) :
    SignatureJs.signature (.arr (ts.map DecideLink.encS)) (fun a b => DecideJs.decide f a b) lf c s = .error e :=
  signature_err _ _ lf c _ rfl s e he (by rw [scanD_extracted]; exact h)

open MDA.Core MDA.DecideLink in
/-- Per una formula chiusa ben formata con carburante sufficiente e tabelle corrette, la firma
estratta termina ed è certificata sulla lista dei modelli, nello stesso ordine. -/
theorem signature_certified {p : Core.Formula} {f : Nat} (ok : p.ok (fun _ => none) = true)
    (hf : Formula.height p < f) {ts : List Tables.Tables} (good : ExtractedScan.Good ts) (lf : Nat) (s : St) :
    ∃ cs s', SignatureJs.signature (.arr (ts.map DecideLink.encS)) (fun a b => DecideJs.decide f a b) lf
        (DecideLink.encF p) s = .ok (.str (String.mk cs), s') ∧
      Signature.Certified p (ExtractedScan.models ts) (String.mk cs) := by
  obtain ⟨cs, hr, hc⟩ := ExtractedScan.certifiedRun ok hf good 3000000
  obtain ⟨s', hs⟩ := signature_run ts f lf _ s cs hr
  exact ⟨cs, s', hs, hc⟩

#print axioms scanD_extracted
#print axioms signature_run
#print axioms signature_run_err
#print axioms signature_certified

end MDA.SignatureLink
