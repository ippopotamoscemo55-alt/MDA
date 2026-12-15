import CompareJs
import ValidateLink
/-!
P0.4 · confronto delle firme. `check` di `run` (engine.js) è estratto in CompareJs.lean con `witness`
e `pool` come parametri astratti. `check_spec` caratterizza i tre esiti; `refuted_sound`,
`bounded_sound` e `refuted_wins` li leggono sui valori di verità registrati dalle firme.
-/
namespace MDA.CompareLink
open MDA.Js MDA.CompareJs MDA.ValidateLink

/-- Carattere `i` di una firma (unità UTF-16 per testi nel piano di base). -/
def ch (a : String) (i : Nat) : Option Char := a.data[i]?
def atS (a : String) (i : Nat) : Val := match ch a i with | some c => .str (String.singleton c) | none => .undef
/-- Il modello `i` confuta: `a[i]` è 1 e `b[i]` è 0. -/
def Ref (a b : String) (i : Nat) : Prop := ch a i = some '1' ∧ ch b i = some '0'
/-- Posizione indecisa: né `a[i]` è 0 né `b[i]` è 1, e almeno uno è `?`. -/
def Unk (a b : String) (i : Nat) : Prop :=
  ch a i ≠ some '0' ∧ ch b i ≠ some '1' ∧ (ch a i = some '?' ∨ ch b i = some '?')
def Bmp (a : String) : Prop := a.any (·.toNat > 0xFFFF) = false

instance (a b : String) (i : Nat) : Decidable (Ref a b i) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : String) (i : Nat) : Decidable (Unk a b i) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def setC (s : St) (x : String) (v : Val) : St := { s with env := fun y => if y = cellKey x then some v else s.env y }

theorem cellE_some {x : String} {v : Val} {s : St} (h : s.env (cellKey x) = some v) : cellE x s = Except.ok (v, s) := by
  show (match s.env (cellKey x) with
    | some v => (Except.ok (v, s) : Except Exc (Val × St)) | none => .error .unsupported) = _
  rw [h]

theorem atV_str {a : String} (ha : Bmp a) (i : Nat) (s : St) : atV (.str a) (.num i) s = .ok (atS a i, s) := by
  simp only [Bmp] at ha
  have : ¬ ((i : Int) < 0) := by omega
  simp only [atV, ha, Bool.false_eq_true, ↓reduceIte, this, Int.toNat_ofNat, atS, ch, pure_run]
  rfl

theorem atS_eq (a : String) (i : Nat) (c : Char) (s : St) :
    strictEq (atS a i) (.str (String.singleton c)) s = .ok (decide (ch a i = some c), s) := by
  unfold atS
  cases h : ch a i with
  | none => rfl
  | some d =>
    simp only [strictEq_str]
    congr 3
    apply propext; constructor
    · intro e; have := congrArg String.data e; simp [String.singleton] at this; simp [this]
    · intro e; cases e; rfl

theorem s1 : "1" = String.singleton '1' := rfl
theorem s0 : "0" = String.singleton '0' := rfl
theorem sq : "?" = String.singleton '?' := rfl

theorem atE_run (o i : M Val) (s : St) : atE o i s = thenR (o s) fun x s => thenR (i s) fun y s => atV x y s := by
  simp only [atE, bind_run]; congr; funext x s'; simp only [bind_run]
theorem incE_some {n : Int} {s : St} (h : s.env (cellKey "i") = some (.num n)) :
    incE "i" s = .ok (.num (n + 1), setC s "i" (.num (n + 1))) := by
  show (match s.env (cellKey "i") with
    | some (.num n) => (Except.ok (.num (n + 1), _) : Except Exc (Val × St)) | _ => .error .unsupported) = _
  rw [h]; rfl
theorem assignE_run (x : String) (v : Val) (s : St) : assignE x (lit v) s = .ok (v, setC s x v) := rfl
theorem objE_two (k1 k2 : String) (e1 e2 : M Val) (s : St) :
    objE [(k1, e1), (k2, e2)] s = thenR (e1 s) fun v1 s => thenR (e2 s) fun v2 s => .ok (.obj [(k1, v1), (k2, v2)], s) := by
  simp only [objE, List.mapM_cons, List.mapM_nil, map_bind, bind_assoc, pure_bind, map_pure, bind_run, pure_run]
  congr; funext a s'; simp only [bind_run, pure_run]; rfl
theorem setC_ui {s : St} {v : Val} : (setC s "unknown" v).env (cellKey "i") = s.env (cellKey "i") := by
  simp [setC, cellKey]
theorem setC_iu {s : St} {v : Val} : (setC s "i" v).env (cellKey "unknown") = s.env (cellKey "unknown") := by
  simp [setC, cellKey]
theorem setC_eq {s : St} {x : String} {v : Val} : (setC s x v).env (cellKey x) = some v := by simp [setC]

/-- Corpo del ciclo `for` di `check`, come generato. -/
def Bd (w : Val → M Val) (pool a b : Val) : Stmt :=
  seq (seq (ifS (andE (eqE (atE (pure a) (cellE "i")) (lit (.str "1"))) (eqE (atE (pure b) (cellE "i")) (lit (.str "0")))) (ret (objE [("status", lit (.str "refuted")), ("witness", (atE (pure pool) (cellE "i")) >>= fun c => w c)])) (skip)) (ifS (andE (andE (neE (atE (pure a) (cellE "i")) (lit (.str "0"))) (neE (atE (pure b) (cellE "i")) (lit (.str "1")))) (orE (eqE (atE (pure a) (cellE "i")) (lit (.str "?"))) (eqE (atE (pure b) (cellE "i")) (lit (.str "?"))))) (exprS (assignE "unknown" (lit (.bool true)))) (skip))) (exprS (incE "i"))

theorem B_run (w : Val → M Val) (pool : Val) {a b : String} (ha : Bmp a) (hb : Bmp b) {i : Nat} {s : St}
    (hi : s.env (cellKey "i") = some (.num i)) :
    Bd w pool (.str a) (.str b) s =
      if Ref a b i then
        thenR (atV pool (.num i) s) fun p s => thenR (w p s) fun v s =>
          .ok (some (.obj [("status", .str "refuted"), ("witness", v)]), s)
      else .ok (none, setC (if Unk a b i then setC s "unknown" (.bool true) else s) "i" (.num (i + 1))) := by
  have hR : Ref a b i ↔ ch a i = some '1' ∧ ch b i = some '0' := Iff.rfl
  have hU : Unk a b i ↔ _ := Iff.rfl
  by_cases h1 : ch a i = some '1' <;> by_cases h2 : ch b i = some '0' <;>
    by_cases h3 : ch a i = some '0' <;> by_cases h4 : ch b i = some '1' <;>
    by_cases h5 : ch a i = some '?' <;> by_cases h6 : ch b i = some '?' <;>
    simp_all [Bd, seq_run, ifS_run, andE_run, orE_run, eqE_run, neE_run, atE_run, pure_run, thenR_ok, lit_run,
      cellE_some hi, atV_str ha, atV_str hb, s1, s0, sq, atS_eq, Ref, Unk, skip_run, exprS_run, incE_some, assignE_run,
      setC_ui, setC_iu, ret_run, objE_two, Js.toBool, condR, bind_run, thenR_thenR, optR_some]
def Cd (a : Val) : M Val := ltE (cellE "i") (getE (pure a) (lit (.str "length")))

theorem C_run {a : String} (ha : Bmp a) {i : Nat} {s : St} (hi : s.env (cellKey "i") = some (.num i)) :
    Cd (.str a) s = .ok (.bool (decide (i < a.length)), s) := by
  simp only [Bmp] at ha
  simp [Cd, ltE, bind_run, cellE_some hi, getE_run, Js.get, ha]

/-- Esito del ciclo: un primo indice che confuta, oppure la fine con `unknown` aggiornato. -/
theorem loop (w : Val → M Val) (pool : Val) {a b : String} (ha : Bmp a) (hb : Bmp b) :
    ∀ k (i : Nat) (u : Bool) (s : St) (r : Option Val) (s' : St),
    s.env (cellKey "i") = some (.num i) → s.env (cellKey "unknown") = some (.bool u) →
    (u = true ↔ ∃ j < i, Unk a b j) → (∀ j < i, ¬Ref a b j) → i ≤ a.length →
    whileS (Cd (.str a)) (Bd w pool (.str a) (.str b)) k s = .ok (r, s') →
    (∃ j, i ≤ j ∧ j < a.length ∧ Ref a b j ∧ (∀ l < j, ¬Ref a b l) ∧
      ∃ p v s1 s2 s3, atV pool (.num j) s1 = .ok (p, s2) ∧ w p s2 = .ok (v, s3) ∧
        r = some (.obj [("status", .str "refuted"), ("witness", v)])) ∨
    (r = none ∧ (∀ j < a.length, ¬Ref a b j) ∧
      ∃ u', s'.env (cellKey "unknown") = some (.bool u') ∧ (u' = true ↔ ∃ j < a.length, Unk a b j)) := by
  intro k
  induction k with
  | zero => intro i u s r s' _ _ _ _ _ h; cases h
  | succ k ih =>
    intro i u s r s' hi hu hU hR hle h
    simp only [whileS, bind_run] at h
    rw [C_run ha hi] at h
    simp only [thenR_ok] at h
    by_cases hlt : i < a.length
    · simp only [hlt, decide_true, Js.toBool, ite_true, bind_run] at h
      rw [B_run w pool ha hb hi] at h
      by_cases hr : Ref a b i
      · left
        simp only [hr, ite_true, thenR_thenR] at h
        obtain ⟨p, s2, hp, h⟩ := thenR_eq_ok h
        obtain ⟨v, s3, hv, h⟩ := thenR_eq_ok h
        simp only [thenR_ok] at h
        obtain ⟨rfl, -⟩ := ok_inj h
        exact ⟨i, Nat.le_refl _, hlt, hr, hR, p, v, s, s2, s3, hp, hv, rfl⟩
      · simp only [hr, ite_false, thenR_ok] at h
        have hi' : (setC (if Unk a b i then setC s "unknown" (.bool true) else s) "i" (.num (i + 1))).env (cellKey "i") =
            some (.num ((i + 1 : Nat) : Int)) := by rw [setC_eq]; simp
        have hu' : (setC (if Unk a b i then setC s "unknown" (.bool true) else s) "i" (.num (i + 1))).env (cellKey "unknown") =
            some (.bool (u || decide (Unk a b i))) := by
          rw [setC_iu]; by_cases hk : Unk a b i <;> simp [hk, setC_eq, hu]
        have := ih (i + 1) _ _ r s' hi' hu' ?_ ?_ (by omega) h
        · rcases this with ⟨j, hj, hjl, hjr, hjm, rest⟩ | hn
          · exact .inl ⟨j, by omega, hjl, hjr, hjm, rest⟩
          · exact .inr hn
        · rw [Bool.or_eq_true, hU, decide_eq_true_iff]
          constructor
          · rintro (⟨j, hj, hk⟩ | hk)
            · exact ⟨j, by omega, hk⟩
            · exact ⟨i, by omega, hk⟩
          · rintro ⟨j, hj, hk⟩
            by_cases e : j = i
            · subst e; exact .inr hk
            · exact .inl ⟨j, by omega, hk⟩
        · intro j hj
          by_cases e : j = i
          · subst e; exact hr
          · exact hR j (by omega)
    · simp only [hlt, decide_false, Js.toBool, Bool.false_eq_true, ite_false] at h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      have he : i = a.length := by omega
      subst he
      exact .inr ⟨rfl, hR, u, hu, hU⟩

theorem objE_one (k : String) (e : M Val) (s : St) :
    objE [(k, e)] s = thenR (e s) fun v s => .ok (.obj [(k, v)], s) := by
  simp only [objE, List.mapM_cons, List.mapM_nil, map_bind, bind_assoc, pure_bind, map_pure, bind_run, pure_run]
  rfl

theorem seqRight_run (a : M Unit) (b : Stmt) (s : St) : (a *> b) s = thenR (a s) fun _ s => b s := by
  show (a >>= fun _ => b) s = _
  rw [bind_run]
theorem cellInit_run (x : String) (v : Val) (s : St) : cellInit x v s = .ok ((), setC s x v) := Eq.trans rfl rfl

/-- `check(a, b)` estratto da `run` in engine.js, per firme nel piano di base. Tre esiti esclusivi:
`refuted` con il primo indice `j` in cui `a[j]` è 1 e `b[j]` è 0 e il testimone calcolato da `pool[j]`;
`unknown` se nessun indice confuta e almeno uno è indeciso; `bounded` altrimenti. -/
theorem check_spec (w : Val → M Val) (pool : Val) (fuel : Nat) {a b : String} (ha : Bmp a) (hb : Bmp b)
    {st : St} {r : Val} {st' : St} (h : check w pool fuel (.str a) (.str b) st = .ok (r, st')) :
    (∃ j < a.length, Ref a b j ∧ (∀ l < j, ¬Ref a b l) ∧
      ∃ p v s1 s2 s3, atV pool (.num j) s1 = .ok (p, s2) ∧ w p s2 = .ok (v, s3) ∧
        r = .obj [("status", .str "refuted"), ("witness", v)]) ∨
    ((∀ j < a.length, ¬Ref a b j) ∧ (∃ j < a.length, Unk a b j) ∧ r = .obj [("status", .str "unknown")]) ∨
    ((∀ j < a.length, ¬Ref a b j ∧ ¬Unk a b j) ∧ r = .obj [("status", .str "bounded")]) := by
  simp only [check] at h
  js_run at h
  simp only [seqRight_run, cellInit_run, skip_run, thenR_ok, optR_none, thenR_thenR] at h
  obtain ⟨o, s1, hw, h⟩ := thenR_eq_ok h
  have hl := loop w pool ha hb fuel 0 false _ o s1 (by rw [setC_eq]; rfl) (by rw [setC_iu, setC_eq])
    (by simp) (by simp) (by omega) hw
  rcases hl with ⟨j, _, hj, hr, hm, p, v, s1', s2, s3, hp, hv, rfl⟩ | ⟨rfl, hR, u', hu', hU⟩
  · simp only [optR_some, thenR_ok] at h
    obtain ⟨rfl, -⟩ := ok_inj h
    exact .inl ⟨j, hj, hr, hm, p, v, s1', s2, s3, hp, hv, rfl⟩
  · simp only [optR_none, objE_one, condE_run, cellE_some hu', thenR_ok, optR_some] at h
    cases u' with
    | true =>
      simp only [Js.toBool, ite_true, lit_run, condR_true, thenR_ok, optR_some] at h
      obtain ⟨rfl, -⟩ := ok_inj h
      exact .inr (.inl ⟨hR, hU.1 rfl, rfl⟩)
    | false =>
      simp only [Js.toBool, Bool.false_eq_true, ite_false, lit_run, condR_false, thenR_ok, optR_some] at h
      obtain ⟨rfl, -⟩ := ok_inj h
      refine .inr (.inr ⟨fun j hj => ⟨hR j hj, fun hk => ?_⟩, rfl⟩)
      have := hU.2 ⟨j, hj, hk⟩; cases this

/-! ## Lettura semantica delle firme -/

/-- Una firma `a` registra i valori `P i` sui modelli esaminati: 1 vero, 0 falso, `?` non deciso. -/
def SigOk (P : Nat → Bool) (a : String) : Prop :=
  ∀ i, (ch a i = some '1' → P i = true) ∧ (ch a i = some '0' → P i = false)

/-- Alfabeto delle firme prodotte da `signature`. -/
def Bits (a : String) : Prop := ∀ c ∈ a.data, c = '0' ∨ c = '1' ∨ c = '?'

theorem ch_mem {a : String} {i : Nat} (h : i < a.length) : ∃ c, ch a i = some c ∧ c ∈ a.data := by
  have h' : i < a.data.length := by simpa [String.length] using h
  exact ⟨a.data[i], by simp [ch, h'], List.getElem_mem h'⟩

/-- `refuted`: nel modello comune `j` la premessa è vera e la conclusione falsa. -/
theorem refuted_sound {P Q : Nat → Bool} {a b : String} (hP : SigOk P a) (hQ : SigOk Q b) {j : Nat}
    (h : Ref a b j) : P j = true ∧ Q j = false :=
  ⟨(hP j).1 h.1, (hQ j).2 h.2⟩

/-- `bounded`: su ogni modello esaminato la premessa implica la conclusione, se la seconda firma
copre la prima (stessa lista di modelli). -/
theorem bounded_sound {P Q : Nat → Bool} {a b : String} (hP : SigOk P a) (hQ : SigOk Q b)
    (ha : Bits a) (hb : Bits b) (hlen : a.length ≤ b.length)
    (h : ∀ j < a.length, ¬Ref a b j ∧ ¬Unk a b j) : ∀ j < a.length, P j = true → Q j = true := by
  intro j hj hp
  obtain ⟨c, hc, hcm⟩ := ch_mem hj
  obtain ⟨d, hd, hdm⟩ := ch_mem (Nat.lt_of_lt_of_le hj hlen)
  obtain ⟨h1, h2⟩ := h j hj
  rcases ha c hcm with rfl | rfl | rfl <;> rcases hb d hdm with rfl | rfl | rfl
  all_goals first
    | exact (hQ j).1 hd
    | (rw [(hP j).2 hc] at hp; cases hp)
    | exact (h1 ⟨hc, hd⟩).elim
    | exact (h2 ⟨by simp [hc], by simp [hd], by simp [hc, hd]⟩).elim

/-- Un `?` non cancella un controesempio: se un indice confuta, l'esito è `refuted`. -/
theorem refuted_wins (w : Val → M Val) (pool : Val) (fuel : Nat) {a b : String} (ha : Bmp a) (hb : Bmp b)
    {st : St} {r : Val} {st' : St} (h : check w pool fuel (.str a) (.str b) st = .ok (r, st'))
    {j : Nat} (hj : j < a.length) (hr : Ref a b j) :
    ∃ i < a.length, Ref a b i ∧ ∃ v, r = .obj [("status", .str "refuted"), ("witness", v)] := by
  rcases check_spec w pool fuel ha hb h with ⟨i, hi, hri, _, _, v, _, _, _, _, _, rfl⟩ | ⟨hR, _⟩ | ⟨hR, _⟩
  · exact ⟨i, hi, hri, v, rfl⟩
  · exact (hR j hj hr).elim
  · exact ((hR j hj).1 hr).elim

/-- Firme disallineate: con `b` più corta, un 1 senza corrispondente non confuta e non è indeciso,
quindi `check("1", "")` dà `bounded`. `bounded_sound` richiede perciò `a.length ≤ b.length`. -/
theorem misaligned : (∀ j < "1".length, ¬Ref "1" "" j ∧ ¬Unk "1" "" j) := by
  intro j hj
  have h1 : "1".length = 1 := rfl
  have : j = 0 := by omega
  subst this
  simp [Ref, Unk, ch]

#print axioms check_spec
#print axioms bounded_sound
#print axioms refuted_wins
#print axioms misaligned
end MDA.CompareLink
