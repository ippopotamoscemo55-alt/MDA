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

/-! ## Bit e operatori a 32 bit sugli atomi -/

theorem testBit_hi {x j : Nat} (hx : x < 2 ^ 32) (hj : 32 ≤ j) : x.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj))

theorem pow_and_ne (i v : Nat) : (((1 <<< i) &&& v) != 0) = v.testBit i := by
  rw [Nat.one_shiftLeft]
  cases h : v.testBit i
  · have : (2 ^ i &&& v) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hij : i = j
      · subst hij; simp [h]
      · simp [hij]
    simp [this]
  · have : (2 ^ i &&& v) ≠ 0 := by
      intro h0
      have := congrArg (·.testBit i) h0
      simp [Nat.testBit_and, Nat.testBit_two_pow, h] at this
    simp [this]

theorem and_pow_ne (i v : Nat) : ((v &&& (1 <<< i)) != 0) = v.testBit i := by
  rw [Nat.and_comm]; exact pow_and_ne i v

theorem sub_bits (u w : Nat) (hu : u < 2 ^ 32) :
    ((u &&& (w ^^^ 4294967295)) = 0) ↔ ((u &&& w) = u) := by
  have m : (4294967295 : Nat) = 2 ^ 32 - 1 := rfl
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    have := congrArg (·.testBit j) h
    simp only [m, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit] at this ⊢
    by_cases hj : j < 32
    · cases hu' : u.testBit j <;> cases hw : w.testBit j <;> simp_all
    · rw [testBit_hi (j := j) hu (by omega)]; simp
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    have := congrArg (·.testBit j) h
    simp only [m, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit] at this ⊢
    by_cases hj : j < 32
    · cases hu' : u.testBit j <;> cases hw : w.testBit j <;> simp_all
    · rw [testBit_hi (j := j) hu (by omega)]; simp

theorem bnot_nat (w : Nat) (hw : w < 2 ^ 32) : bnot (.num (w : Int)) = pure (signed (w ^^^ 4294967295)) := by
  funext s
  simp only [bnot, u32_nat w hw]
  rfl

theorem band_signed (u r : Nat) (hu : u < 2 ^ 31) (hr : r < 2 ^ 32) :
    band (.num (u : Int)) (signed r) = pure (.num ((u &&& r : Nat) : Int)) := by
  funext s
  have hu32 : u32 (signed r) = .ok r := by
    simp only [signed, wrap, two32, two31]
    have e : ((r : Int) % 4294967296) = r := Int.emod_eq_of_lt (Int.ofNat_nonneg r) (by omega)
    rw [e]
    split
    · simp only [u32, two32]; congr 1
      have : ((r : Int) - 4294967296) % 4294967296 = r := by omega
      rw [this]; rfl
    · exact u32_nat r hr
  have hl : u &&& r < 2 ^ 31 := Nat.lt_of_le_of_lt Nat.and_le_left hu
  simp only [band, u32_nat u (by omega), hu32]
  show Except.ok (signed (u &&& r), s) = _
  rw [signed_nat _ hl]; rfl

theorem decide_cast_eq (a b : Nat) : decide ((a : Int) = b) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp [Int.ofNat_inj]
theorem decide_cast_zero (a : Nat) : decide ((a : Int) = 0) = (a == 0) := by
  rw [Bool.eq_iff_iff]; simp; omega
theorem cast_bne_zero (a : Nat) : ((a : Int) != 0) = (a != 0) := by
  rw [Bool.eq_iff_iff]; simp; omega

theorem sub_beq (u w : Nat) (hu : u < 2 ^ 32) :
    (u &&& (w ^^^ 4294967295) == 0) = (u &&& w == u) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact sub_bits u w hu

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

include hs hp in
theorem ev_atom : ∀ (a : Atom) (sc : Scope) (env : Env) (je : String → Option Val) (k fuel : Nat),
    a.ok sc = true → Bounds T sc env → Rel sc je env → Atom.height a < fuel →
    ev tr (encS T) fuel (encA a) ⟨je, k⟩ =
      if Budget.atomCost a ≤ k then .ok (.bool (runT T env a), ⟨je, ↑(k - Budget.atomCost a)⟩)
      else .error .limit := by
  obtain ⟨hn, hil, hun⟩ := shape_parts T hs hp
  obtain ⟨-, -, -, -, -, hint, huni⟩ := sound_parts hs
  have h31 := pow_le31 hn
  have hfl := full_lt hs
  intro a
  cases a with
  | eq x y =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp [Atom.height] at hf; omega⟩
    simp only [Atom.ok, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => simp only [encA]; rw [ev.eq_2]; js_run; simp [Budget.atomCost]
    | succ k =>
      simp only [encA]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      rw [ev_var T tr x sc env je (k) g hr (by simp [h.1])]
      by_cases hc2 : 1 ≤ k
      · simp only [if_pos hc2]; js_run
        rw [ev_var T tr y sc env je (k - 1) g hr (by simp [h.2])]
        by_cases hc1 : 1 ≤ k - 1
        · simp only [if_pos hc1]; js_run
          rw [if_pos (by simp [Budget.atomCost, Budget.nodes]; omega)]
          simp only [Except.ok.injEq, Prod.mk.injEq, St.mk.injEq, true_and, Val.bool.injEq]
          refine ⟨?_, Int.ofNat_inj.mpr (by simp [Budget.atomCost, Budget.nodes]; omega)⟩
          simp [runT, Budget.atomCost, Budget.nodes, decide_cast_eq, decide_cast_zero, cast_bne_zero]
        · simp only [if_neg hc1]; js_run
          rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
      · simp only [if_neg hc2]; js_run
        rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
  | mem x a =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp [Atom.height] at hf; omega⟩
    simp only [Atom.ok, Bool.and_eq_true, beq_iff_eq] at h
    have hx := (hb x .X h.1).1
    simp only [bound] at hx
    have hv := (term_valT hs sc env hb a h.2).2
    cases k with
    | zero => simp only [encA]; rw [ev.eq_2]; js_run; simp [Budget.atomCost]
    | succ k =>
      simp only [encA]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      rw [ev_var T tr x sc env je (k) g hr (by simp [h.1])]
      by_cases hc2 : 1 ≤ k
      · simp only [if_pos hc2]; js_run
        simp only [shl_nat (env x) (by omega)]; js_run
        rw [ev_term T hs hp tr a sc env je (k - 1) (g + 1) h.2 hb hr (by simp [Atom.height] at hf; omega)]
        by_cases hc1 : Budget.nodes a ≤ k - 1
        · simp only [if_pos hc1]; js_run
          have h2 : 1 <<< env x < 2 ^ 31 := by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
          simp only [band_nat (1 <<< env x) (valT T env a) h2 (by omega)]; js_run
          rw [if_pos (by simp [Budget.atomCost, Budget.nodes]; omega)]
          simp only [Except.ok.injEq, Prod.mk.injEq, St.mk.injEq, true_and, Val.bool.injEq]
          refine ⟨?_, Int.ofNat_inj.mpr (by simp [Budget.atomCost, Budget.nodes]; omega)⟩
          simp [runT, ← pow_and_ne, Budget.atomCost, Budget.nodes, decide_cast_eq, decide_cast_zero, cast_bne_zero]
        · simp only [if_neg hc1]; js_run
          rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
      · simp only [if_neg hc2]; js_run
        rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
  | member a x =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp [Atom.height] at hf; omega⟩
    simp only [Atom.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hx, hF⟩ := hb x .F h.2
    simp only [bound] at hx
    obtain ⟨F, hT⟩ := Option.isSome_iff_exists.1 (hF rfl)
    obtain ⟨hn4, -⟩ := hun (by simp [hT])
    have h16 : 2 ^ 2 ^ T.n ≤ 2 ^ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hn4)
    have h4 : 2 ^ T.n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hn4
    have hv := (term_valT hs sc env hb a h.1).2
    cases k with
    | zero => simp only [encA]; rw [ev.eq_2]; js_run; simp [Budget.atomCost]
    | succ k =>
      simp only [encA]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      rw [ev_term T hs hp tr a sc env je (k) (g + 1) h.1 hb hr (by simp [Atom.height] at hf; omega)]
      by_cases hc2 : Budget.nodes a ≤ k
      · simp only [if_pos hc2]; js_run
        rw [ev_var T tr x sc env je (k - Budget.nodes a) g hr (by simp [h.2])]
        by_cases hc1 : 1 ≤ k - Budget.nodes a
        · simp only [if_pos hc1]; js_run
          simp only [shl_nat (valT T env a) (by omega)]; js_run
          have h2 : 1 <<< valT T env a < 2 ^ 31 := by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
          simp only [band_nat' (env x) (1 <<< valT T env a) (by omega) h2]; js_run
          rw [if_pos (by simp [Budget.atomCost, Budget.nodes]; omega)]
          simp only [Except.ok.injEq, Prod.mk.injEq, St.mk.injEq, true_and, Val.bool.injEq]
          refine ⟨?_, Int.ofNat_inj.mpr (by simp [Budget.atomCost, Budget.nodes]; omega)⟩
          simp [runT, ← and_pow_ne, Budget.atomCost, Budget.nodes, decide_cast_eq, decide_cast_zero, cast_bne_zero]
        · simp only [if_neg hc1]; js_run
          rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
      · simp only [if_neg hc2]; js_run
        rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
  | sub a b =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp [Atom.height] at hf; omega⟩
    simp only [Atom.ok, Bool.and_eq_true] at h
    have hv := (term_valT hs sc env hb a h.1).2
    have hw := (term_valT hs sc env hb b h.2).2
    cases k with
    | zero => simp only [encA]; rw [ev.eq_2]; js_run; simp [Budget.atomCost]
    | succ k =>
      simp only [encA]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      rw [ev_term T hs hp tr a sc env je (k) (g + 1) h.1 hb hr (by simp [Atom.height] at hf; omega)]
      by_cases hc2 : Budget.nodes a ≤ k
      · simp only [if_pos hc2]; js_run
        rw [ev_term T hs hp tr b sc env je (k - Budget.nodes a) (g + 1) h.2 hb hr (by simp [Atom.height] at hf; omega)]
        by_cases hc1 : Budget.nodes b ≤ k - Budget.nodes a
        · simp only [if_pos hc1]; js_run
          simp only [bnot_nat (valT T env b) (by omega)]; js_run
          simp only [band_signed (valT T env a) (valT T env b ^^^ 4294967295) (by omega) (Nat.xor_lt_two_pow (by omega) (by decide))]; js_run
          rw [if_pos (by simp [Budget.atomCost, Budget.nodes]; omega)]
          simp only [Except.ok.injEq, Prod.mk.injEq, St.mk.injEq, true_and, Val.bool.injEq]
          refine ⟨?_, Int.ofNat_inj.mpr (by simp [Budget.atomCost, Budget.nodes]; omega)⟩
          simp [runT, sub_beq (valT T env a) (valT T env b) (by omega), Budget.atomCost, Budget.nodes, decide_cast_eq, decide_cast_zero, cast_bne_zero]
        · simp only [if_neg hc1]; js_run
          rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
      · simp only [if_neg hc2]; js_run
        rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
  | disj a b =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp [Atom.height] at hf; omega⟩
    simp only [Atom.ok, Bool.and_eq_true] at h
    have hv := (term_valT hs sc env hb a h.1).2
    have hw := (term_valT hs sc env hb b h.2).2
    cases k with
    | zero => simp only [encA]; rw [ev.eq_2]; js_run; simp [Budget.atomCost]
    | succ k =>
      simp only [encA]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      rw [ev_term T hs hp tr a sc env je (k) (g + 1) h.1 hb hr (by simp [Atom.height] at hf; omega)]
      by_cases hc2 : Budget.nodes a ≤ k
      · simp only [if_pos hc2]; js_run
        rw [ev_term T hs hp tr b sc env je (k - Budget.nodes a) (g + 1) h.2 hb hr (by simp [Atom.height] at hf; omega)]
        by_cases hc1 : Budget.nodes b ≤ k - Budget.nodes a
        · simp only [if_pos hc1]; js_run
          simp only [band_nat (valT T env a) (valT T env b) (by omega) (by omega)]; js_run
          rw [if_pos (by simp [Budget.atomCost, Budget.nodes]; omega)]
          simp only [Except.ok.injEq, Prod.mk.injEq, St.mk.injEq, true_and, Val.bool.injEq]
          refine ⟨?_, Int.ofNat_inj.mpr (by simp [Budget.atomCost, Budget.nodes]; omega)⟩
          simp [runT, Budget.atomCost, Budget.nodes, decide_cast_eq, decide_cast_zero, cast_bne_zero]
        · simp only [if_neg hc1]; js_run
          rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
      · simp only [if_neg hc2]; js_run
        rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
  | same a b =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp [Atom.height] at hf; omega⟩
    simp only [Atom.ok, Bool.and_eq_true] at h
    have hv := (term_valT hs sc env hb a h.1).2
    have hw := (term_valT hs sc env hb b h.2).2
    cases k with
    | zero => simp only [encA]; rw [ev.eq_2]; js_run; simp [Budget.atomCost]
    | succ k =>
      simp only [encA]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      rw [ev_term T hs hp tr a sc env je (k) (g + 1) h.1 hb hr (by simp [Atom.height] at hf; omega)]
      by_cases hc2 : Budget.nodes a ≤ k
      · simp only [if_pos hc2]; js_run
        rw [ev_term T hs hp tr b sc env je (k - Budget.nodes a) (g + 1) h.2 hb hr (by simp [Atom.height] at hf; omega)]
        by_cases hc1 : Budget.nodes b ≤ k - Budget.nodes a
        · simp only [if_pos hc1]; js_run
          rw [if_pos (by simp [Budget.atomCost, Budget.nodes]; omega)]
          simp only [Except.ok.injEq, Prod.mk.injEq, St.mk.injEq, true_and, Val.bool.injEq]
          refine ⟨?_, Int.ofNat_inj.mpr (by simp [Budget.atomCost, Budget.nodes]; omega)⟩
          simp [runT, Budget.atomCost, Budget.nodes, decide_cast_eq, decide_cast_zero, cast_bne_zero]
        · simp only [if_neg hc1]; js_run
          rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
      · simp only [if_neg hc2]; js_run
        rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
  | opened a =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp [Atom.height] at hf; omega⟩
    simp only [Atom.ok] at h
    have hv := (term_valT hs sc env hb a h).2
    cases k with
    | zero => simp only [encA]; rw [ev.eq_2]; js_run; simp [Budget.atomCost]
    | succ k =>
      simp only [encA]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      rw [ev_term T hs hp tr a sc env je (k) (g + 1) h hb hr (by simp [Atom.height] at hf; omega)]
      by_cases hc1 : Budget.nodes a ≤ k
      · simp only [if_pos hc1]; js_run
        simp only [get_interior, thenR_ok, get_nums T.interior (valT T env a) (by omega)]; js_run
        rw [if_pos (by simp [Budget.atomCost, Budget.nodes]; omega)]
        simp only [Except.ok.injEq, Prod.mk.injEq, St.mk.injEq, true_and, Val.bool.injEq]
        refine ⟨?_, Int.ofNat_inj.mpr (by simp [Budget.atomCost, Budget.nodes]; omega)⟩
        simp [runT, Budget.atomCost, Budget.nodes, decide_cast_eq, decide_cast_zero, cast_bne_zero]
      · simp only [if_neg hc1]; js_run
        rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]
  | closed a =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp [Atom.height] at hf; omega⟩
    simp only [Atom.ok] at h
    have hv := (term_valT hs sc env hb a h).2
    cases k with
    | zero => simp only [encA]; rw [ev.eq_2]; js_run; simp [Budget.atomCost]
    | succ k =>
      simp only [encA]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      rw [ev_term T hs hp tr a sc env je (k) (g + 1) h hb hr (by simp [Atom.height] at hf; omega)]
      by_cases hc1 : Budget.nodes a ≤ k
      · simp only [if_pos hc1]; js_run
        have hx := Nat.xor_lt_two_pow hfl hv
        simp only [get_full, get_interior, thenR_ok, bxor_nat T.full (valT T env a) (by omega) (by omega), get_nums T.interior (T.full ^^^ valT T env a) (by omega)]; js_run
        simp only [get_nums T.interior (T.full ^^^ valT T env a) (by omega)]; js_run
        rw [if_pos (by simp [Budget.atomCost, Budget.nodes]; omega)]
        simp only [Except.ok.injEq, Prod.mk.injEq, St.mk.injEq, true_and, Val.bool.injEq]
        refine ⟨?_, Int.ofNat_inj.mpr (by simp [Budget.atomCost, Budget.nodes]; omega)⟩
        simp [runT, Budget.atomCost, Budget.nodes, decide_cast_eq, decide_cast_zero, cast_bne_zero]
      · simp only [if_neg hc1]; js_run
        rw [if_neg (by simp [Budget.atomCost, Budget.nodes]; omega)]


/-! ## Formule: esiti con budget e ambiente mutabile -/

/-- Il risultato JS corrisponde a quello di `execTB`; l'ambiente JS cresce e resta coerente. -/
def Agrees (je : String → Option Val) : Option (Bool × Env × Nat) → Except Exc (Val × St) → Prop
  | none, .error e => e = .limit
  | some (b, e', k'), .ok (v, st) => v = .bool b ∧ st.left = (k' : Int) ∧
      (∀ y, (je y).isSome → (st.env y).isSome) ∧ (∀ y w, st.env y = some w → w = .num (e' y))
  | _, _ => False

omit hs hp in
theorem agrees_none {je j} (h : Agrees je none j) : j = .error .limit := by
  cases j with
  | error e => simp [Agrees] at h; rw [h]
  | ok p => simp [Agrees] at h

omit hs hp in
theorem agrees_some {je b e' k' j} (h : Agrees je (some (b, e', k')) j) :
    ∃ je', j = .ok (.bool b, ⟨je', k'⟩) ∧ (∀ y, (je y).isSome → (je' y).isSome) ∧
      (∀ y w, je' y = some w → w = .num (e' y)) := by
  cases j with
  | error e => simp [Agrees] at h
  | ok p =>
    obtain ⟨v, ⟨je', l⟩⟩ := p
    simp only [Agrees] at h
    obtain ⟨rfl, rfl, h1, h2⟩ := h
    exact ⟨je', rfl, h1, h2⟩

include hs in
theorem execTB_frame (f : Formula) (sc : Scope) (env : Env) (k : Nat) (b : Bool) (e' : Env) (k' : Nat)
    (h : f.ok sc = true) (hb : Bounds T sc env) (hr : execTB T f env k = some (b, e', k')) :
    Frame sc env e' := by
  have h1 := budget_sound T f env k b e' k' hr
  have h2 := execT_correct hs f sc env (b, e') h hb h1
  have h3 := (exec_correct T.space f sc env env h (fun _ _ => rfl)).2
  rw [← h2] at h3
  exact h3

omit hs hp in
theorem rel_next {sc je env je' env'} (hr : Rel sc je env) (hm : ∀ y, (je y).isSome → (je' y).isSome)
    (hc : ∀ y w, je' y = some w → w = .num (env' y)) : Rel sc je' env' :=
  ⟨fun y hy => hm y (hr.1 y hy), hc⟩

/-- Esito di un passo del ciclo: `none` se si prosegue, `some` con il valore restituito. -/
def BodyAgrees (all : Bool) (je : String → Option Val) :
    Option (Bool × Env × Nat) → Except Exc (Option Val × St) → Prop
  | none, .error e => e = .limit
  | some (b, e', k'), .ok (o, st) => o = (if b = all then none else some (.bool b)) ∧ st.left = (k' : Int) ∧
      (∀ y, (je y).isSome → (st.env y).isSome) ∧ (∀ y w, st.env y = some w → w = .num (e' y))
  | _, _ => False

omit hs hp in
theorem bodyAgrees_none {all je j} (h : BodyAgrees all je none j) : j = .error .limit := by
  cases j with
  | error e => simp [BodyAgrees] at h; rw [h]
  | ok p => simp [BodyAgrees] at h

omit hs hp in
theorem bodyAgrees_some {all je b e' k' j} (h : BodyAgrees all je (some (b, e', k')) j) :
    ∃ je', j = .ok ((if b = all then none else some (.bool b)), ⟨je', k'⟩) ∧
      (∀ y, (je y).isSome → (je' y).isSome) ∧ (∀ y w, je' y = some w → w = .num (e' y)) := by
  cases j with
  | error e => simp [BodyAgrees] at h
  | ok p =>
    obtain ⟨o, ⟨je', l⟩⟩ := p
    simp only [BodyAgrees] at h
    obtain ⟨rfl, rfl, h1, h2⟩ := h
    exact ⟨je', rfl, h1, h2⟩

omit hs hp in
/-- Il ciclo `for (const v of s[y])` generato coincide con `scanB`, elemento per elemento. -/
theorem loop (all : Bool) (x : String) (a : Formula) (sc : Scope) (P : Nat → Prop) (body : Val → Stmt)
    (hbody : ∀ v env je k, P v → Rel sc je env → Bounds T sc env →
      BodyAgrees all je (execTB T a (Core.bind env x v) k) (body (.num v) ⟨je, k⟩))
    (hframe : ∀ v env k b e' k', P v → Bounds T sc env →
      execTB T a (Core.bind env x v) k = some (b, e', k') → Frame sc env e') :
    ∀ vs : List Nat, (∀ v ∈ vs, P v) → ∀ env je k, Rel sc je env → Bounds T sc env →
      BodyAgrees all je (scanB all x (execTB T a) vs env k)
        (forOf.go body (vs.map fun (v : Nat) => Val.num ↑v) ⟨je, k⟩) := by
  intro vs
  induction vs with
  | nil =>
    intro _ env je k hr _
    simp only [scanB, List.map_nil, forOf_go_nil, BodyAgrees, if_pos rfl, true_and]
    exact ⟨by simp, fun _ h => h, hr.2⟩
  | cons v vs ih =>
    intro hv env je k hr hb
    have hP := hv v List.mem_cons_self
    have h1 := hbody v env je k hP hr hb
    simp only [List.map_cons, forOf_go_cons, seq_run, scanB]
    cases hA : execTB T a (Core.bind env x v) k with
    | none =>
      rw [hA] at h1
      rw [bodyAgrees_none h1]
      simp [thenR_error, BodyAgrees]
    | some r =>
      obtain ⟨b, e', k'⟩ := r
      rw [hA] at h1
      obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some h1
      rw [hj, thenR_ok]
      have hf := hframe v env k b e' k' hP hb hA
      by_cases hball : b = all
      · subst hball
        simp only [if_pos rfl, optR_none]
        have h2 := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw)) e' je' k'
          (rel_next hr hm hc) (bounds_frame hb hf)
        cases hS : scanB b x (execTB T a) vs e' k' with
        | none => rw [hS] at h2; rw [bodyAgrees_none h2]; simp [BodyAgrees]
        | some q =>
          obtain ⟨b2, e2, k2⟩ := q
          rw [hS] at h2
          obtain ⟨je2, hj2, hm2, hc2⟩ := bodyAgrees_some h2
          rw [hj2]
          simp only [BodyAgrees, true_and]
          exact ⟨rfl, rfl, fun y hy => hm2 y (hm y hy), hc2⟩
      · simp only [if_neg hball, optR_some, BodyAgrees, true_and]
        have : b = !all := by cases b <;> cases all <;> simp_all
        refine ⟨by simp [this], hm, hc⟩

include hs hp in
theorem ev_formula : ∀ (f : Formula) (sc : Scope) (env : Env) (je : String → Option Val) (k fuel : Nat),
    f.ok sc = true → Bounds T sc env → Rel sc je env → Formula.height f < fuel →
    Agrees je (execTB T f env k) (ev tr (encS T) fuel (encF f) ⟨je, k⟩) := by
  intro f
  induction f with
  | atom a =>
    intro sc env je k fuel h hb hr hf
    rw [encF, ev_atom T hs hp tr a sc env je k fuel h hb hr (by simpa [Formula.height] using hf)]
    by_cases hc : Budget.atomCost a ≤ k
    · simp [execTB, pay, hc, Agrees]; exact hr.2
    · simp [execTB, pay, hc, Agrees]
  | neg a ih =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Formula.height] at hf; omega⟩
    cases k with
    | zero => simp only [encF]; rw [ev.eq_2]; js_run; simp [execTB, pay, Agrees]
    | succ k =>
      simp only [encF]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      have hb1 := hb
      have hr1 := hr
      have i1 := ih sc env je k f h hb1 hr1 (by simp [Formula.height] at hf; omega)
      cases hA1 : execTB T _ env k with
      | none =>
        rw [hA1] at i1; rw [agrees_none i1]
        js_run
        simp [execTB, pay, hA1, Agrees]
      | some r =>
        obtain ⟨b1, e1, k1⟩ := r
        rw [hA1] at i1
        obtain ⟨je1, hj1, hm1, hc1⟩ := agrees_some i1
        rw [hj1]; js_run
        simp [execTB, pay, hA1, Agrees]
        exact ⟨hm1, hc1⟩
  | conj a c iha ihc =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Formula.height] at hf; omega⟩
    cases k with
    | zero => simp only [encF]; rw [ev.eq_2]; js_run; simp [execTB, pay, Agrees]
    | succ k =>
      simp only [encF]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      simp only [Formula.ok, Bool.and_eq_true] at h
      have hb1 := hb
      have hr1 := hr
      have i1 := iha sc env je k f h.1 hb1 hr1 (by simp [Formula.height] at hf; omega)
      cases hA1 : execTB T _ env k with
      | none =>
        rw [hA1] at i1; rw [agrees_none i1]
        js_run
        simp [execTB, pay, hA1, Agrees]
      | some r =>
        obtain ⟨b1, e1, k1⟩ := r
        rw [hA1] at i1
        obtain ⟨je1, hj1, hm1, hc1⟩ := agrees_some i1
        rw [hj1]; js_run
        cases b1
        · js_run
          simp [execTB, pay, hA1, Agrees]
          exact ⟨hm1, hc1⟩
        · js_run
          have hfr := execTB_frame T hs a sc env k _ e1 k1 h.1 hb hA1
          have hb2 := bounds_frame hb hfr
          have hr2 := rel_next hr hm1 hc1
          have i2 := ihc sc e1 je1 k1 f h.2 hb2 hr2 (by simp [Formula.height] at hf; omega)
          cases hA2 : execTB T _ e1 k1 with
          | none =>
            rw [hA2] at i2; rw [agrees_none i2]
            js_run
            simp [execTB, pay, hA1, hA2, Agrees]
          | some r =>
            obtain ⟨b2, e2, k2⟩ := r
            rw [hA2] at i2
            obtain ⟨je2, hj2, hm2, hc2⟩ := agrees_some i2
            rw [hj2]; js_run
            simp [execTB, pay, hA1, hA2, Agrees]
            exact ⟨fun y hy => hm2 y (hm1 y hy), hc2⟩
  | disj a c iha ihc =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Formula.height] at hf; omega⟩
    cases k with
    | zero => simp only [encF]; rw [ev.eq_2]; js_run; simp [execTB, pay, Agrees]
    | succ k =>
      simp only [encF]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      simp only [Formula.ok, Bool.and_eq_true] at h
      have hb1 := hb
      have hr1 := hr
      have i1 := iha sc env je k f h.1 hb1 hr1 (by simp [Formula.height] at hf; omega)
      cases hA1 : execTB T _ env k with
      | none =>
        rw [hA1] at i1; rw [agrees_none i1]
        js_run
        simp [execTB, pay, hA1, Agrees]
      | some r =>
        obtain ⟨b1, e1, k1⟩ := r
        rw [hA1] at i1
        obtain ⟨je1, hj1, hm1, hc1⟩ := agrees_some i1
        rw [hj1]; js_run
        cases b1
        · js_run
          have hfr := execTB_frame T hs a sc env k _ e1 k1 h.1 hb hA1
          have hb2 := bounds_frame hb hfr
          have hr2 := rel_next hr hm1 hc1
          have i2 := ihc sc e1 je1 k1 f h.2 hb2 hr2 (by simp [Formula.height] at hf; omega)
          cases hA2 : execTB T _ e1 k1 with
          | none =>
            rw [hA2] at i2; rw [agrees_none i2]
            js_run
            simp [execTB, pay, hA1, hA2, Agrees]
          | some r =>
            obtain ⟨b2, e2, k2⟩ := r
            rw [hA2] at i2
            obtain ⟨je2, hj2, hm2, hc2⟩ := agrees_some i2
            rw [hj2]; js_run
            simp [execTB, pay, hA1, hA2, Agrees]
            exact ⟨fun y hy => hm2 y (hm1 y hy), hc2⟩
        · js_run
          simp [execTB, pay, hA1, Agrees]
          exact ⟨hm1, hc1⟩
  | imp a c iha ihc =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Formula.height] at hf; omega⟩
    cases k with
    | zero => simp only [encF]; rw [ev.eq_2]; js_run; simp [execTB, pay, Agrees]
    | succ k =>
      simp only [encF]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      simp only [Formula.ok, Bool.and_eq_true] at h
      have hb1 := hb
      have hr1 := hr
      have i1 := iha sc env je k f h.1 hb1 hr1 (by simp [Formula.height] at hf; omega)
      cases hA1 : execTB T _ env k with
      | none =>
        rw [hA1] at i1; rw [agrees_none i1]
        js_run
        simp [execTB, pay, hA1, Agrees]
      | some r =>
        obtain ⟨b1, e1, k1⟩ := r
        rw [hA1] at i1
        obtain ⟨je1, hj1, hm1, hc1⟩ := agrees_some i1
        rw [hj1]; js_run
        cases b1
        · js_run
          simp [execTB, pay, hA1, Agrees]
          exact ⟨hm1, hc1⟩
        · js_run
          have hfr := execTB_frame T hs a sc env k _ e1 k1 h.1 hb hA1
          have hb2 := bounds_frame hb hfr
          have hr2 := rel_next hr hm1 hc1
          have i2 := ihc sc e1 je1 k1 f h.2 hb2 hr2 (by simp [Formula.height] at hf; omega)
          cases hA2 : execTB T _ e1 k1 with
          | none =>
            rw [hA2] at i2; rw [agrees_none i2]
            js_run
            simp [execTB, pay, hA1, hA2, Agrees]
          | some r =>
            obtain ⟨b2, e2, k2⟩ := r
            rw [hA2] at i2
            obtain ⟨je2, hj2, hm2, hc2⟩ := agrees_some i2
            rw [hj2]; js_run
            simp [execTB, pay, hA1, hA2, Agrees]
            exact ⟨fun y hy => hm2 y (hm1 y hy), hc2⟩
  | iff a c iha ihc =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Formula.height] at hf; omega⟩
    cases k with
    | zero => simp only [encF]; rw [ev.eq_2]; js_run; simp [execTB, pay, Agrees]
    | succ k =>
      simp only [encF]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      simp only [Formula.ok, Bool.and_eq_true] at h
      have hb1 := hb
      have hr1 := hr
      have i1 := iha sc env je k f h.1 hb1 hr1 (by simp [Formula.height] at hf; omega)
      cases hA1 : execTB T _ env k with
      | none =>
        rw [hA1] at i1; rw [agrees_none i1]
        js_run
        simp [execTB, pay, hA1, Agrees]
      | some r =>
        obtain ⟨b1, e1, k1⟩ := r
        rw [hA1] at i1
        obtain ⟨je1, hj1, hm1, hc1⟩ := agrees_some i1
        rw [hj1]; js_run
        have hfr := execTB_frame T hs a sc env k _ e1 k1 h.1 hb hA1
        have hb2 := bounds_frame hb hfr
        have hr2 := rel_next hr hm1 hc1
        have i2 := ihc sc e1 je1 k1 f h.2 hb2 hr2 (by simp [Formula.height] at hf; omega)
        cases hA2 : execTB T _ e1 k1 with
        | none =>
          rw [hA2] at i2; rw [agrees_none i2]
          js_run
          simp [execTB, pay, hA1, hA2, Agrees]
        | some r =>
          obtain ⟨b2, e2, k2⟩ := r
          rw [hA2] at i2
          obtain ⟨je2, hj2, hm2, hc2⟩ := agrees_some i2
          rw [hj2]; js_run
          simp [execTB, pay, hA1, hA2, Agrees]
          refine ⟨?_, fun y hy => hm2 y (hm1 y hy), hc2⟩
          cases b1 <;> cases b2 <;> rfl

  | univ x d a ih =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Formula.height] at hf; omega⟩
    simp only [Formula.ok, Bool.and_eq_true] at h
    obtain ⟨hx, ha⟩ := h
    have hsx : sc x = none := by simpa using hx
    cases k with
    | zero => simp only [encF]; rw [ev.eq_2]; js_run; simp [execTB, pay, Agrees]
    | succ k =>
      simp only [encF]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      cases hd : T.dom d with
      | none =>
        have hdF : d = .F := by cases d <;> simp_all [Tables.dom]
        subst hdF
        have hTF : T.F = none := by simpa [Tables.dom] using hd
        simp only [Dom.text]; js_run
        simp only [get_F, hTF]; js_run
        simp [execTB, pay, hd, Agrees]
      | some vs =>
        obtain ⟨-, hvs⟩ := dom_spec hs hd
        have hbody : ∀ v env' je' k', (v < bound T.n d ∧ (d = .F → T.F.isSome)) → Rel sc je' env' →
            Bounds T sc env' →
            BodyAgrees true je' (execTB T a (Core.bind env' x v) k')
              (ev_for1 (ev tr (encS T) f) (.str x) (encF a) (.bool true) (.num v) ⟨je', k'⟩) := by
          intro v env' je' k' hP hr' hb'
          simp only [ev_for1]; js_run
          have hr2 : Rel (Core.bind sc x (some d)) (fun y => if y = x then some (Val.num ↑v) else je' y)
              (Core.bind env' x v) := by
            refine ⟨fun y hy => ?_, fun y w hw => ?_⟩
            · by_cases hyx : y = x
              · simp [hyx]
              · simp only [hyx, if_false]; exact hr'.1 y (by simpa [Core.bind, hyx] using hy)
            · by_cases hyx : y = x
              · simp [hyx] at hw; simp [Core.bind, hyx, ← hw]
              · simp only [hyx, if_false] at hw; rw [hr'.2 y w hw]; simp [Core.bind, hyx]
          have hb2 : Bounds T (Core.bind sc x (some d)) (Core.bind env' x v) := by
            intro y d' hy
            by_cases hyx : y = x
            · subst hyx; simp [Core.bind] at hy; subst hy; simpa [Core.bind] using hP
            · simp only [Core.bind, hyx, if_false] at hy ⊢; exact hb' y d' hy
          have i := ih (Core.bind sc x (some d)) (Core.bind env' x v) _ k' f ha hb2 hr2
            (by simp [Formula.height] at hf; omega)
          cases hA : execTB T a (Core.bind env' x v) k' with
          | none => rw [hA] at i; rw [agrees_none i]; js_run; simp [BodyAgrees]
          | some r =>
            obtain ⟨b, e', k''⟩ := r
            rw [hA] at i
            obtain ⟨je3, hj, hm, hc⟩ := agrees_some i
            rw [hj]; js_run
            have hm' : ∀ y, (je' y).isSome → (je3 y).isSome := fun y hy => hm y (by
              by_cases hyx : y = x <;> simp [hyx, hy])
            cases b <;> simp [BodyAgrees, hm', hc] <;> exact ⟨hm', hc⟩
        have hframe : ∀ v env' k' b e' k'', (v < bound T.n d ∧ (d = .F → T.F.isSome)) → Bounds T sc env' →
            execTB T a (Core.bind env' x v) k' = some (b, e', k'') → Frame sc env' e' := by
          intro v env' k' b e' k'' hP hb' hA
          have hb2 : Bounds T (Core.bind sc x (some d)) (Core.bind env' x v) := by
            intro y d' hy
            by_cases hyx : y = x
            · subst hyx; simp [Core.bind] at hy; subst hy; simpa [Core.bind] using hP
            · simp only [Core.bind, hyx, if_false] at hy ⊢; exact hb' y d' hy
          have hfr := execTB_frame T hs a _ _ k' b e' k'' ha hb2 hA
          intro y hy
          have hyx : y ≠ x := by intro e; subst e; simp [hsx] at hy
          have := hfr y (by simpa [Core.bind, hyx] using hy)
          simpa [Core.bind, hyx] using this
        have L := loop T true x a sc _ _ hbody hframe vs hvs env je k hr hb
        cases d
        case X =>
          simp only [Dom.text]; js_run
          have hg := get_dom T .X vs hd
          simp only [Dom.text] at hg; simp only [hg]; js_run
          simp only [nums, forOf_run]
          cases hS : scanB true x (execTB T a) vs env k with
          | none =>
            rw [hS] at L; rw [bodyAgrees_none L]; js_run
            simp [execTB, pay, hd, hS, Agrees]
          | some r =>
            obtain ⟨b, e', k'⟩ := r
            rw [hS] at L
            obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some L
            rw [hj]
            cases b <;> (js_run; simp [execTB, pay, hd, hS, Agrees]) <;> exact ⟨hm, hc⟩
        case S =>
          simp only [Dom.text]; js_run
          have hg := get_dom T .S vs hd
          simp only [Dom.text] at hg; simp only [hg]; js_run
          simp only [nums, forOf_run]
          cases hS : scanB true x (execTB T a) vs env k with
          | none =>
            rw [hS] at L; rw [bodyAgrees_none L]; js_run
            simp [execTB, pay, hd, hS, Agrees]
          | some r =>
            obtain ⟨b, e', k'⟩ := r
            rw [hS] at L
            obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some L
            rw [hj]
            cases b <;> (js_run; simp [execTB, pay, hd, hS, Agrees]) <;> exact ⟨hm, hc⟩
        case O =>
          simp only [Dom.text]; js_run
          have hg := get_dom T .O vs hd
          simp only [Dom.text] at hg; simp only [hg]; js_run
          simp only [nums, forOf_run]
          cases hS : scanB true x (execTB T a) vs env k with
          | none =>
            rw [hS] at L; rw [bodyAgrees_none L]; js_run
            simp [execTB, pay, hd, hS, Agrees]
          | some r =>
            obtain ⟨b, e', k'⟩ := r
            rw [hS] at L
            obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some L
            rw [hj]
            cases b <;> (js_run; simp [execTB, pay, hd, hS, Agrees]) <;> exact ⟨hm, hc⟩
        case C =>
          simp only [Dom.text]; js_run
          have hg := get_dom T .C vs hd
          simp only [Dom.text] at hg; simp only [hg]; js_run
          simp only [nums, forOf_run]
          cases hS : scanB true x (execTB T a) vs env k with
          | none =>
            rw [hS] at L; rw [bodyAgrees_none L]; js_run
            simp [execTB, pay, hd, hS, Agrees]
          | some r =>
            obtain ⟨b, e', k'⟩ := r
            rw [hS] at L
            obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some L
            rw [hj]
            cases b <;> (js_run; simp [execTB, pay, hd, hS, Agrees]) <;> exact ⟨hm, hc⟩
        case F =>
          simp only [Dom.text]; js_run
          obtain ⟨F, hT⟩ : ∃ F, T.F = some F := by
            cases hT : T.F with
            | none => simp [Tables.dom, hT] at hd
            | some F => exact ⟨F, rfl⟩
          simp only [get_F, hT]; js_run
          have hFv : vs = F := by simpa [Tables.dom, hT, eq_comm] using hd
          rw [← hFv]
          simp only [nums, forOf_run]; js_run
          cases hS : scanB true x (execTB T a) vs env k with
          | none =>
            rw [hS] at L; rw [bodyAgrees_none L]; js_run
            simp [execTB, pay, hd, hS, Agrees]
          | some r =>
            obtain ⟨b, e', k'⟩ := r
            rw [hS] at L
            obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some L
            rw [hj]
            cases b <;> (js_run; simp [execTB, pay, hd, hS, Agrees]) <;> exact ⟨hm, hc⟩
  | exist x d a ih =>
    intro sc env je k fuel h hb hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [Formula.height] at hf; omega⟩
    simp only [Formula.ok, Bool.and_eq_true] at h
    obtain ⟨hx, ha⟩ := h
    have hsx : sc x = none := by simpa using hx
    cases k with
    | zero => simp only [encF]; rw [ev.eq_2]; js_run; simp [execTB, pay, Agrees]
    | succ k =>
      simp only [encF]; rw [ev.eq_2]; js_run; simp only [quant]; js_run
      cases hd : T.dom d with
      | none =>
        have hdF : d = .F := by cases d <;> simp_all [Tables.dom]
        subst hdF
        have hTF : T.F = none := by simpa [Tables.dom] using hd
        simp only [Dom.text]; js_run
        simp only [get_F, hTF]; js_run
        simp [execTB, pay, hd, Agrees]
      | some vs =>
        obtain ⟨-, hvs⟩ := dom_spec hs hd
        have hbody : ∀ v env' je' k', (v < bound T.n d ∧ (d = .F → T.F.isSome)) → Rel sc je' env' →
            Bounds T sc env' →
            BodyAgrees false je' (execTB T a (Core.bind env' x v) k')
              (ev_for1 (ev tr (encS T) f) (.str x) (encF a) (.bool false) (.num v) ⟨je', k'⟩) := by
          intro v env' je' k' hP hr' hb'
          simp only [ev_for1]; js_run
          have hr2 : Rel (Core.bind sc x (some d)) (fun y => if y = x then some (Val.num ↑v) else je' y)
              (Core.bind env' x v) := by
            refine ⟨fun y hy => ?_, fun y w hw => ?_⟩
            · by_cases hyx : y = x
              · simp [hyx]
              · simp only [hyx, if_false]; exact hr'.1 y (by simpa [Core.bind, hyx] using hy)
            · by_cases hyx : y = x
              · simp [hyx] at hw; simp [Core.bind, hyx, ← hw]
              · simp only [hyx, if_false] at hw; rw [hr'.2 y w hw]; simp [Core.bind, hyx]
          have hb2 : Bounds T (Core.bind sc x (some d)) (Core.bind env' x v) := by
            intro y d' hy
            by_cases hyx : y = x
            · subst hyx; simp [Core.bind] at hy; subst hy; simpa [Core.bind] using hP
            · simp only [Core.bind, hyx, if_false] at hy ⊢; exact hb' y d' hy
          have i := ih (Core.bind sc x (some d)) (Core.bind env' x v) _ k' f ha hb2 hr2
            (by simp [Formula.height] at hf; omega)
          cases hA : execTB T a (Core.bind env' x v) k' with
          | none => rw [hA] at i; rw [agrees_none i]; js_run; simp [BodyAgrees]
          | some r =>
            obtain ⟨b, e', k''⟩ := r
            rw [hA] at i
            obtain ⟨je3, hj, hm, hc⟩ := agrees_some i
            rw [hj]; js_run
            have hm' : ∀ y, (je' y).isSome → (je3 y).isSome := fun y hy => hm y (by
              by_cases hyx : y = x <;> simp [hyx, hy])
            cases b <;> simp [BodyAgrees, hm', hc] <;> exact ⟨hm', hc⟩
        have hframe : ∀ v env' k' b e' k'', (v < bound T.n d ∧ (d = .F → T.F.isSome)) → Bounds T sc env' →
            execTB T a (Core.bind env' x v) k' = some (b, e', k'') → Frame sc env' e' := by
          intro v env' k' b e' k'' hP hb' hA
          have hb2 : Bounds T (Core.bind sc x (some d)) (Core.bind env' x v) := by
            intro y d' hy
            by_cases hyx : y = x
            · subst hyx; simp [Core.bind] at hy; subst hy; simpa [Core.bind] using hP
            · simp only [Core.bind, hyx, if_false] at hy ⊢; exact hb' y d' hy
          have hfr := execTB_frame T hs a _ _ k' b e' k'' ha hb2 hA
          intro y hy
          have hyx : y ≠ x := by intro e; subst e; simp [hsx] at hy
          have := hfr y (by simpa [Core.bind, hyx] using hy)
          simpa [Core.bind, hyx] using this
        have L := loop T false x a sc _ _ hbody hframe vs hvs env je k hr hb
        cases d
        case X =>
          simp only [Dom.text]; js_run
          have hg := get_dom T .X vs hd
          simp only [Dom.text] at hg; simp only [hg]; js_run
          simp only [nums, forOf_run]
          cases hS : scanB false x (execTB T a) vs env k with
          | none =>
            rw [hS] at L; rw [bodyAgrees_none L]; js_run
            simp [execTB, pay, hd, hS, Agrees]
          | some r =>
            obtain ⟨b, e', k'⟩ := r
            rw [hS] at L
            obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some L
            rw [hj]
            cases b <;> (js_run; simp [execTB, pay, hd, hS, Agrees]) <;> exact ⟨hm, hc⟩
        case S =>
          simp only [Dom.text]; js_run
          have hg := get_dom T .S vs hd
          simp only [Dom.text] at hg; simp only [hg]; js_run
          simp only [nums, forOf_run]
          cases hS : scanB false x (execTB T a) vs env k with
          | none =>
            rw [hS] at L; rw [bodyAgrees_none L]; js_run
            simp [execTB, pay, hd, hS, Agrees]
          | some r =>
            obtain ⟨b, e', k'⟩ := r
            rw [hS] at L
            obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some L
            rw [hj]
            cases b <;> (js_run; simp [execTB, pay, hd, hS, Agrees]) <;> exact ⟨hm, hc⟩
        case O =>
          simp only [Dom.text]; js_run
          have hg := get_dom T .O vs hd
          simp only [Dom.text] at hg; simp only [hg]; js_run
          simp only [nums, forOf_run]
          cases hS : scanB false x (execTB T a) vs env k with
          | none =>
            rw [hS] at L; rw [bodyAgrees_none L]; js_run
            simp [execTB, pay, hd, hS, Agrees]
          | some r =>
            obtain ⟨b, e', k'⟩ := r
            rw [hS] at L
            obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some L
            rw [hj]
            cases b <;> (js_run; simp [execTB, pay, hd, hS, Agrees]) <;> exact ⟨hm, hc⟩
        case C =>
          simp only [Dom.text]; js_run
          have hg := get_dom T .C vs hd
          simp only [Dom.text] at hg; simp only [hg]; js_run
          simp only [nums, forOf_run]
          cases hS : scanB false x (execTB T a) vs env k with
          | none =>
            rw [hS] at L; rw [bodyAgrees_none L]; js_run
            simp [execTB, pay, hd, hS, Agrees]
          | some r =>
            obtain ⟨b, e', k'⟩ := r
            rw [hS] at L
            obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some L
            rw [hj]
            cases b <;> (js_run; simp [execTB, pay, hd, hS, Agrees]) <;> exact ⟨hm, hc⟩
        case F =>
          simp only [Dom.text]; js_run
          obtain ⟨F, hT⟩ : ∃ F, T.F = some F := by
            cases hT : T.F with
            | none => simp [Tables.dom, hT] at hd
            | some F => exact ⟨F, rfl⟩
          simp only [get_F, hT]; js_run
          have hFv : vs = F := by simpa [Tables.dom, hT, eq_comm] using hd
          rw [← hFv]
          simp only [nums, forOf_run]; js_run
          cases hS : scanB false x (execTB T a) vs env k with
          | none =>
            rw [hS] at L; rw [bodyAgrees_none L]; js_run
            simp [execTB, pay, hd, hS, Agrees]
          | some r =>
            obtain ⟨b, e', k'⟩ := r
            rw [hS] at L
            obtain ⟨je', hj, hm, hc⟩ := bodyAgrees_some L
            rw [hj]
            cases b <;> (js_run; simp [execTB, pay, hd, hS, Agrees]) <;> exact ⟨hm, hc⟩

include hs hp in
/-- `decide` estratto da engine.js, su una formula chiusa ben tipata, coincide con `execTB`. -/
theorem decide_agrees (f : Formula) (hok : f.ok (fun _ => none) = true) (k fuel : Nat)
    (hfuel : Formula.height f < fuel) (je : String → Option Val) :
    Agrees (fun _ => none) (execTB T f (fun _ => 0) k) (DecideJs.decide fuel (encF f) (encS T) ⟨je, k⟩) := by
  have hr : Rel (fun _ => none) (fun _ => none) (fun _ => 0) := ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
  have hb : Bounds T (fun _ => none) (fun _ => 0) := fun _ _ h => by simp at h
  have h := ev_formula T hs hp (encF f) f (fun _ => none) (fun _ => 0) (fun _ => none) k fuel hok hb hr hfuel
  simp only [DecideJs.decide]; js_run
  cases hA : execTB T f (fun _ => 0) k with
  | none => rw [hA] at h; rw [agrees_none h]; js_run; simp [Agrees]
  | some r =>
    obtain ⟨b, e', k'⟩ := r
    rw [hA] at h
    obtain ⟨je', hj, hm, hc⟩ := agrees_some h
    rw [hj]; js_run
    simp only [Agrees, true_and]
    exact ⟨fun _ h => by simp at h, hc⟩

include hs hp in
/-- Ogni valore restituito da `decide` è il valore di verità della formula nello spazio. -/
theorem decide_correct (f : Formula) (hok : f.ok (fun _ => none) = true) (k fuel : Nat)
    (hfuel : Formula.height f < fuel) (st : St) (v : Val) (st' : St)
    (h : DecideJs.decide fuel (encF f) (encS T) ⟨st.env, k⟩ = .ok (v, st')) :
    v = .bool (f.run T.space (fun _ => 0)) := by
  have ha := decide_agrees T hs hp f hok k fuel hfuel st.env
  rw [h] at ha
  cases hA : execTB T f (fun _ => 0) k with
  | none => rw [hA] at ha; simp [Agrees] at ha
  | some r =>
    obtain ⟨b, e', k'⟩ := r
    rw [hA] at ha
    simp only [Agrees] at ha
    rw [ha.1, decide_sound T hs f hok _ _ _ _ _ hA]

include hs hp in
/-- `decide` termina sempre con un valore o con LIMIT: mai `fail`, carburante o costrutti estranei. -/
theorem decide_limit (f : Formula) (hok : f.ok (fun _ => none) = true) (k fuel : Nat)
    (hfuel : Formula.height f < fuel) (je : String → Option Val) (e : Exc)
    (h : DecideJs.decide fuel (encF f) (encS T) ⟨je, k⟩ = .error e) : e = .limit := by
  have ha := decide_agrees T hs hp f hok k fuel hfuel je
  rw [h] at ha
  cases hA : execTB T f (fun _ => 0) k with
  | none => rw [hA] at ha; simpa [Agrees] using ha
  | some r => obtain ⟨b, e', k'⟩ := r; rw [hA] at ha; simp [Agrees] at ha

end

#print axioms decide_correct
#print axioms decide_limit

end MDA.DecideLink
