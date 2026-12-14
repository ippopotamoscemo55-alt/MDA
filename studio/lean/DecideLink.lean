import DecideJs
import JsRun
import Visits
/-!
Collegamento generale fra il `decide` estratto automaticamente da engine.js
(DecideJs.lean, generato da extract.js) e `Visits.execTB`.
-/
namespace MDA.DecideLink
open MDA.Js MDA.DecideJs MDA.Core MDA.Mutable MDA.Tables MDA.Visits

/-! ## Codifica degli alberi e delle tabelle come valori JavaScript -/

def encT : Term → Val
  | .var x => .str x
  | .sing x => .arr [.str "sing", .str x]
  | .unionF f => .arr [.str "@union", .str f]
  | .neg a => .arr [.str "neg", encT a]
  | .interior a => .arr [.str "int", encT a]
  | .cl a => .arr [.str "cl", encT a]
  | .meet a b => .arr [.str "meet", encT a, encT b]
  | .join a b => .arr [.str "join", encT a, encT b]

def encA : Atom → Val
  | .eq x y => .arr [.str "eq", .str x, .str y]
  | .mem x a => .arr [.str "in", .str x, encT a]
  | .member a f => .arr [.str "@member", encT a, .str f]
  | .sub a b => .arr [.str "sub", encT a, encT b]
  | .disj a b => .arr [.str "disj", encT a, encT b]
  | .same a b => .arr [.str "same", encT a, encT b]
  | .opened a => .arr [.str "open", encT a]
  | .closed a => .arr [.str "closed", encT a]

def encF : Formula → Val
  | .atom a => encA a
  | .neg a => .arr [.str "not", encF a]
  | .conj a b => .arr [.str "and", encF a, encF b]
  | .disj a b => .arr [.str "or", encF a, encF b]
  | .imp a b => .arr [.str "imp", encF a, encF b]
  | .iff a b => .arr [.str "iff", encF a, encF b]
  | .univ x d a => .arr [.str "all", .str x, .str d.text, encF a]
  | .exist x d a => .arr [.str "ex", .str x, .str d.text, encF a]

def nums (l : List Nat) : Val := .arr (l.map fun (v : Nat) => Val.num ↑v)

/-- L'oggetto restituito da `model(m)`, senza il campo `m` che `decide` non legge. -/
def encS (T : Tables) : Val := .obj [
  ("X", nums T.X), ("O", nums T.O), ("C", nums T.C), ("S", nums T.S),
  ("F", match T.F with | some F => nums F | none => .null),
  ("unions", match T.F with | some _ => nums T.unions | none => .undef),
  ("full", .num T.full), ("interior", nums T.interior)]

def Term.height : Term → Nat
  | .var _ => 0
  | .sing _ | .unionF _ => 1
  | .neg a | .interior a | .cl a => 1 + Term.height a
  | .meet a b | .join a b => 1 + max (Term.height a) (Term.height b)

def Atom.height : Atom → Nat
  | .eq _ _ => 1
  | .mem _ a | .member a _ | .opened a | .closed a => 1 + Term.height a
  | .sub a b | .disj a b | .same a b => 1 + max (Term.height a) (Term.height b)

def Formula.height : Formula → Nat
  | .atom a => Atom.height a
  | .neg a | .univ _ _ a | .exist _ _ a => 1 + Formula.height a
  | .conj a b | .disj a b | .imp a b | .iff a b => 1 + max (Formula.height a) (Formula.height b)


/-- Ambiente JS e ambiente Lean: i nomi attivi sono definiti e ogni valore è il numero corrispondente. -/
def Rel (sc : Scope) (je : String → Option Val) (env : Env) : Prop :=
  (∀ y, (sc y).isSome → (je y).isSome) ∧ (∀ y v, je y = some v → v = .num (env y))

theorem rel_get {sc je env y} (h : Rel sc je env) (hy : (sc y).isSome) : je y = some (.num (env y)) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h.1 y hy)
  rw [hv, h.2 y v hv]

/-! ## Aritmetica a 32 bit sui valori del modello -/

theorem u32_nat (a : Nat) (h : a < 2 ^ 32) : u32 (.num (a : Int)) = .ok a := by
  simp only [u32, two32]
  congr 1
  have : ((a : Int) % 4294967296) = a := Int.emod_eq_of_lt (Int.ofNat_nonneg a) (by omega)
  rw [this]; rfl

theorem signed_nat (r : Nat) (h : r < 2 ^ 31) : signed r = .num (r : Int) := by
  simp only [signed, wrap, two32, two31]
  have : ((r : Int) % 4294967296) = r := Int.emod_eq_of_lt (Int.ofNat_nonneg r) (by omega)
  rw [this, if_neg (by omega)]

theorem bxor_nat (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    bxor (.num (a : Int)) (.num (b : Int)) = pure (.num ((a ^^^ b : Nat) : Int)) := by
  funext s
  simp only [bxor, u32_nat a (by omega), u32_nat b (by omega)]
  show Except.ok (signed (a ^^^ b), s) = _
  rw [signed_nat _ (Nat.xor_lt_two_pow ha hb)]; rfl

theorem band_nat (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 32) :
    band (.num (a : Int)) (.num (b : Int)) = pure (.num ((a &&& b : Nat) : Int)) := by
  funext s
  have : a &&& b < 2 ^ 31 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  simp only [band, u32_nat a (by omega), u32_nat b hb]
  show Except.ok (signed (a &&& b), s) = _
  rw [signed_nat _ this]; rfl

theorem band_nat' (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 31) :
    band (.num (a : Int)) (.num (b : Int)) = pure (.num ((a &&& b : Nat) : Int)) := by
  funext s
  have : a &&& b < 2 ^ 31 := Nat.lt_of_le_of_lt Nat.and_le_right hb
  simp only [band, u32_nat a ha, u32_nat b (by omega)]
  show Except.ok (signed (a &&& b), s) = _
  rw [signed_nat _ this]; rfl

theorem bor_nat (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    bor (.num (a : Int)) (.num (b : Int)) = pure (.num ((a ||| b : Nat) : Int)) := by
  funext s
  simp only [bor, u32_nat a (by omega), u32_nat b (by omega)]
  show Except.ok (signed (a ||| b), s) = _
  rw [signed_nat _ (Nat.or_lt_two_pow ha hb)]; rfl

theorem shl_nat (b : Nat) (hb : b < 31) :
    shl (.num 1) (.num (b : Int)) = pure (.num ((1 <<< b : Nat) : Int)) := by
  funext s
  have h2 : 1 <<< b < 2 ^ 31 := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_of_lt (by decide) hb
  have hm : (1 <<< (b % 32)) % 4294967296 = 1 <<< b := by
    rw [Nat.mod_eq_of_lt (by omega : b < 32)]; exact Nat.mod_eq_of_lt (by omega)
  simp only [shl, u32_nat 1 (by decide), u32_nat b (by omega)]
  show Except.ok (signed ((1 <<< (b % 32)) % 4294967296), s) = _
  rw [hm, signed_nat _ h2]; rfl

theorem get_nums (l : List Nat) (v : Nat) (h : v < l.length) :
    Js.get (nums l) (.num (v : Int)) = pure (.num ((l.getD v 0 : Nat) : Int)) := by
  simp only [Js.get, nums]
  rw [if_neg (by omega)]
  simp [List.getD_eq_getElem?_getD, h]

/-- Forma delle tabelle esportate: lunghezze e limiti dei numeri a 32 bit. -/
def shape (T : Tables) : Bool :=
  T.n ≤ 30 && T.interior.length == 2 ^ T.n &&
  match T.F with
  | none => true
  | some _ => T.n ≤ 4 && T.unions.length == 2 ^ 2 ^ T.n

/-! ## Letture dall'oggetto del modello -/

theorem get_full (T : Tables) (s : St) : Js.get (encS T) (.str "full") s = .ok (.num T.full, s) := by
  simp [encS, get_obj]
theorem get_interior (T : Tables) (s : St) : Js.get (encS T) (.str "interior") s = .ok (nums T.interior, s) := by
  simp [encS, get_obj]
theorem get_unions (T : Tables) (F : List Nat) (h : T.F = some F) (s : St) :
    Js.get (encS T) (.str "unions") s = .ok (nums T.unions, s) := by
  simp [encS, get_obj, h]
theorem get_F (T : Tables) (s : St) :
    Js.get (encS T) (.str "F") s = .ok ((match T.F with | some F => nums F | none => .null), s) := by
  simp [encS, get_obj]
theorem get_dom (T : Tables) (d : Dom) (vs : List Nat) (h : T.dom d = some vs) (s : St) :
    Js.get (encS T) (.str d.text) s = .ok (nums vs, s) := by
  cases d <;> simp_all [encS, get_obj, Tables.dom, Dom.text]

section
variable (T : Tables) (hs : T.sound = true) (hp : shape T = true) (tr : Val)

theorem ev_var (x : String) (sc : Scope) (env : Env) (je) (k : Nat) (fuel : Nat)
    (hr : Rel sc je env) (hx : (sc x).isSome) :
    ev tr (encS T) (fuel + 1) (.str x) ⟨je, k⟩ =
      if 1 ≤ k then .ok (.num (env x), ⟨je, ↑(k - 1)⟩) else .error .limit := by
  cases k with
  | zero => simp only [ev]; js_run; simp
  | succ k =>
    have hk : ((k + 1 : Nat) : Int) - 1 = k := by omega
    simp only [ev]; js_run
    simp [rel_get hr hx]

include hs hp in
theorem shape_parts : T.n ≤ 30 ∧ T.interior.length = 2 ^ T.n ∧
    (T.F.isSome → T.n ≤ 4 ∧ T.unions.length = 2 ^ 2 ^ T.n) := by
  unfold shape at hp
  cases hF : T.F <;> simp_all

theorem pow_le31 {n : Nat} (h : n ≤ 30) : 2 ^ n < 2 ^ 31 := Nat.pow_lt_pow_of_lt (by decide) (by omega)

include hs hp in
theorem ev_term : ∀ (t : Term) (sc : Scope) (env : Env) (je : String → Option Val) (k fuel : Nat),
    t.ok sc = true → Bounds T sc env → Rel sc je env → Term.height t < fuel →
    ev tr (encS T) fuel (encT t) ⟨je, k⟩ =
      if Budget.nodes t ≤ k then .ok (.num (valT T env t : Int), ⟨je, ↑(k - Budget.nodes t)⟩)
      else .error .limit := by
  obtain ⟨hn, hil, hun⟩ := shape_parts T hs hp
  obtain ⟨-, -, -, -, -, hint, huni⟩ := sound_parts hs
  have h31 := pow_le31 hn
  have hfl := full_lt hs
  intro t
  induction t with
  | var x =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Term.height] at hf; omega⟩
    simpa [encT, valT, Budget.nodes] using ev_var T tr x sc env je k f hr (isSet_some h)
  | neg a ih =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Term.height] at hf; omega⟩
    cases k with
    | zero => simp only [ev, encT]; js_run; simp [Budget.nodes]
    | succ k =>
      simp only [ev, encT]; js_run; simp only [quant]; js_run
      have ht := term_valT hs sc env hb a h
      rw [ih sc env je k f h hb hr (by simp [Term.height] at hf; omega)]
      by_cases hc : Budget.nodes a ≤ k
      · have hv := ht.2
        simp only [if_pos hc]; js_run
        simp only [get_full, thenR_ok, bxor_nat T.full (valT T env a) (by omega) (by omega)]; js_run
        rw [if_pos (by simp [Budget.nodes]; omega)]
        simp [valT, Budget.nodes]; omega
      · simp only [if_neg hc, thenR_error, Budget.nodes]
        rw [if_neg (by omega)]
  | interior a ih =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Term.height] at hf; omega⟩
    cases k with
    | zero => simp only [ev, encT]; js_run; simp [Budget.nodes]
    | succ k =>
      simp only [ev, encT]; js_run; simp only [quant]; js_run
      have ht := term_valT hs sc env hb a h
      rw [ih sc env je k f h hb hr (by simp [Term.height] at hf; omega)]
      by_cases hc : Budget.nodes a ≤ k
      · have hv := ht.2
        simp only [if_pos hc]; js_run
        simp only [get_interior, thenR_ok, get_nums T.interior (valT T env a) (by omega)]; js_run
        rw [if_pos (by simp [Budget.nodes]; omega)]
        simp [valT, Budget.nodes]; omega
      · simp only [if_neg hc, thenR_error, Budget.nodes]
        rw [if_neg (by omega)]
  | cl a ih =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Term.height] at hf; omega⟩
    cases k with
    | zero => simp only [ev, encT]; js_run; simp [Budget.nodes]
    | succ k =>
      simp only [ev, encT]; js_run; simp only [quant]; js_run
      have ht := term_valT hs sc env hb a h
      rw [ih sc env je k f h hb hr (by simp [Term.height] at hf; omega)]
      by_cases hc : Budget.nodes a ≤ k
      · have hv := ht.2
        simp only [if_pos hc]; js_run
        have hx := Nat.xor_lt_two_pow hfl hv
        have hi := (hint _ hx).2.1
        simp only [get_full, get_interior, thenR_ok, bxor_nat T.full (valT T env a) (by omega) (by omega)]; js_run
        simp only [get_full, get_interior, thenR_ok, get_nums T.interior (T.full ^^^ valT T env a) (by omega)]; js_run
        simp only [bxor_nat T.full (T.interior.getD (T.full ^^^ valT T env a) 0) (by omega) (by omega)]; js_run
        rw [if_pos (by simp [Budget.nodes]; omega)]
        simp [valT, Budget.nodes]; omega
      · simp only [if_neg hc, thenR_error, Budget.nodes]
        rw [if_neg (by omega)]
  | meet a b iha ihb =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Term.height] at hf; omega⟩
    cases k with
    | zero => simp only [ev, encT]; js_run; simp [Budget.nodes]
    | succ k =>
      simp only [ev, encT]; js_run; simp only [quant]; js_run
      simp only [Term.ok, Bool.and_eq_true] at h
      have hv := (term_valT hs sc env hb a h.1).2
      have hw := (term_valT hs sc env hb b h.2).2
      rw [iha sc env je k f h.1 hb hr (by simp [Term.height] at hf; omega)]
      by_cases hc : Budget.nodes a ≤ k
      · simp only [if_pos hc]; js_run
        rw [ihb sc env je (k - Budget.nodes a) f h.2 hb hr (by simp [Term.height] at hf; omega)]
        by_cases hd : Budget.nodes b ≤ k - Budget.nodes a
        · simp only [if_pos hd]; js_run
          simp only [band_nat (valT T env a) (valT T env b) (by omega) (by omega)]; js_run
          rw [if_pos (by simp [Budget.nodes]; omega)]
          simp [valT, Budget.nodes]; omega
        · simp only [if_neg hd, thenR_error]
          rw [if_neg (by simp [Budget.nodes]; omega)]
      · simp only [if_neg hc, thenR_error]
        rw [if_neg (by simp [Budget.nodes]; omega)]
  | join a b iha ihb =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Term.height] at hf; omega⟩
    cases k with
    | zero => simp only [ev, encT]; js_run; simp [Budget.nodes]
    | succ k =>
      simp only [ev, encT]; js_run; simp only [quant]; js_run
      simp only [Term.ok, Bool.and_eq_true] at h
      have hv := (term_valT hs sc env hb a h.1).2
      have hw := (term_valT hs sc env hb b h.2).2
      rw [iha sc env je k f h.1 hb hr (by simp [Term.height] at hf; omega)]
      by_cases hc : Budget.nodes a ≤ k
      · simp only [if_pos hc]; js_run
        rw [ihb sc env je (k - Budget.nodes a) f h.2 hb hr (by simp [Term.height] at hf; omega)]
        by_cases hd : Budget.nodes b ≤ k - Budget.nodes a
        · simp only [if_pos hd]; js_run
          simp only [bor_nat (valT T env a) (valT T env b) (by omega) (by omega)]; js_run
          rw [if_pos (by simp [Budget.nodes]; omega)]
          simp [valT, Budget.nodes]; omega
        · simp only [if_neg hd, thenR_error]
          rw [if_neg (by simp [Budget.nodes]; omega)]
      · simp only [if_neg hc, thenR_error]
        rw [if_neg (by simp [Budget.nodes]; omega)]
  | sing x =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by simp [Term.height] at hf; omega⟩
    simp only [Term.ok, beq_iff_eq] at h
    have hx := (hb x .X h).1
    simp only [bound] at hx
    cases k with
    | zero => simp only [encT]; rw [ev.eq_2]; js_run; simp [Budget.nodes]
    | succ k =>
      simp only [encT]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      rw [ev_var T tr x sc env je k f hr (by simp [h])]
      by_cases hc : 1 ≤ k
      · simp only [if_pos hc]; js_run
        simp only [shl_nat (env x) (by omega)]; js_run
        rw [if_pos (by simp [Budget.nodes]; omega)]
        simp [valT, Budget.nodes]
      · simp only [if_neg hc, thenR_error]
        rw [if_neg (by simp [Budget.nodes]; omega)]
  | unionF g =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by simp [Term.height] at hf; omega⟩
    simp only [Term.ok, beq_iff_eq] at h
    obtain ⟨hx, hF⟩ := hb g .F h
    simp only [bound] at hx
    obtain ⟨F, hT⟩ := Option.isSome_iff_exists.1 (hF rfl)
    obtain ⟨hn4, hul⟩ := hun (by simp [hT])
    have h16 : 2 ^ 2 ^ T.n ≤ 2 ^ 2 ^ 4 :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hn4)
    cases k with
    | zero => simp only [encT]; rw [ev.eq_2]; js_run; simp [Budget.nodes]
    | succ k =>
      simp only [encT]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      rw [ev_var T tr g sc env je k f hr (by simp [h])]
      by_cases hc : 1 ≤ k
      · simp only [if_pos hc]; js_run
        simp only [get_unions T F hT, thenR_ok, get_nums T.unions (env g) (by omega)]; js_run
        rw [if_pos (by simp [Budget.nodes]; omega)]
        simp [valT, Budget.nodes]
      · simp only [if_neg hc, thenR_error]
        rw [if_neg (by simp [Budget.nodes]; omega)]

end
end MDA.DecideLink
