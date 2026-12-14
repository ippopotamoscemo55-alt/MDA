import Mutable
/-!
P0.3 · tabelle di `model(m)` in engine.js.

`model` precalcola per ogni spazio l'interno di ogni sottoinsieme, gli aperti
come punti fissi dell'interno, i chiusi come complementi e, fino a tre punti,
le unioni delle famiglie. `decide` legge queste tabelle invece di ricalcolare
`Space.inside` o il fold di `@union`, e senza famiglie solleva LIMIT al primo
quantificatore su F.

`Tables` contiene le tabelle esportate dal motore. `sound` è un controllo
decidibile che le confronta con `Core.Space`. `execT` è il valutatore mutabile
di Mutable.exec con letture da tabella e LIMIT come `none`.

Teorema principale `execT_correct`: se le tabelle superano `sound`, ogni
esito booleano di `execT` coincide con `Mutable.exec`, quindi con `Core.run`
per le formule chiuse ben tipate. Restano fuori le operazioni a 32 bit
(Bits.lean) e il budget (Budget.lean).
-/
namespace MDA.Tables
open MDA.Core MDA.Mutable

structure Tables where
  n : Nat
  full : Nat
  X : List Nat
  S : List Nat
  O : List Nat
  C : List Nat
  F : Option (List Nat)
  unions : List Nat
  interior : List Nat
deriving Repr

def Tables.space (T : Tables) : Space := ⟨T.n, T.O⟩

def unionFold (m : Space) (f : Nat) : Nat :=
  (m.domain .S).foldl (fun u b => if f.testBit b then u ||| b else u) 0

/-- Confronto decidibile fra le tabelle del motore e `Core.Space`. -/
def Tables.sound (T : Tables) : Bool :=
  T.full == 2 ^ T.n - 1 && T.X == List.range T.n && T.S == List.range (2 ^ T.n) &&
  T.C == T.O.map T.space.compl && T.O.all (· < 2 ^ T.n) &&
  (List.range (2 ^ T.n)).all (fun u =>
    T.interior.getD u 0 == T.space.inside u && T.interior.getD u 0 < 2 ^ T.n &&
    ((T.interior.getD u 0 == u) == T.O.contains u) &&
    ((T.interior.getD (T.full ^^^ u) 0 == T.full ^^^ u) == T.C.contains u)) &&
  match T.F with
  | none => true
  | some F => F == List.range (2 ^ 2 ^ T.n) &&
      F.all (fun f => T.unions.getD f 0 == unionFold T.space f && T.unions.getD f 0 < 2 ^ T.n)

def Tables.dom (T : Tables) : Dom → Option (List Nat)
  | .X => some T.X | .S => some T.S | .O => some T.O | .C => some T.C | .F => T.F

def valT (T : Tables) (e : Env) : Term → Nat
  | .var x => e x
  | .sing x => 1 <<< e x
  | .unionF f => T.unions.getD (e f) 0
  | .neg a => T.full ^^^ valT T e a
  | .interior a => T.interior.getD (valT T e a) 0
  | .cl a => T.full ^^^ T.interior.getD (T.full ^^^ valT T e a) 0
  | .meet a b => valT T e a &&& valT T e b
  | .join a b => valT T e a ||| valT T e b

def runT (T : Tables) (e : Env) : Atom → Bool
  | .eq x y => e x == e y
  | .mem x a => (valT T e a).testBit (e x)
  | .member a f => (e f).testBit (valT T e a)
  | .sub a b => (valT T e a &&& valT T e b) == valT T e a
  | .disj a b => (valT T e a &&& valT T e b) == 0
  | .same a b => valT T e a == valT T e b
  | .opened a => T.interior.getD (valT T e a) 0 == valT T e a
  | .closed a => T.interior.getD (T.full ^^^ valT T e a) 0 == T.full ^^^ valT T e a

def scanT (all : Bool) (x : String) (body : Env → Option (Bool × Env)) :
    List Nat → Env → Option (Bool × Env)
  | [], env => some (all, env)
  | v :: vs, env =>
    match body (bind env x v) with
    | none => none
    | some r => if r.1 = all then scanT all x body vs r.2 else some (!all, r.2)

/-- `engine.decide` con tabelle; `none` è LIMIT. -/
def execT (T : Tables) : Formula → Env → Option (Bool × Env)
  | .atom a, env => some (runT T env a, env)
  | .neg a, env => (execT T a env).map fun r => (!r.1, r.2)
  | .conj a b, env => (execT T a env).bind fun r => if r.1 then execT T b r.2 else some (false, r.2)
  | .disj a b, env => (execT T a env).bind fun r => if r.1 then some (true, r.2) else execT T b r.2
  | .imp a b, env => (execT T a env).bind fun r => if r.1 then execT T b r.2 else some (true, r.2)
  | .iff a b, env => (execT T a env).bind fun r => (execT T b r.2).map fun q => (r.1 == q.1, q.2)
  | .univ x d a, env => (T.dom d).bind fun vs => scanT true x (execT T a) vs env
  | .exist x d a, env => (T.dom d).bind fun vs => scanT false x (execT T a) vs env

/-! ## Limiti dei valori -/

def bound (n : Nat) : Dom → Nat
  | .X => n | .F => 2 ^ 2 ^ n | _ => 2 ^ n

/-- Valori legati entro il dominio; una famiglia esiste solo se la tabella F esiste. -/
def Bounds (T : Tables) (s : Scope) (env : Env) : Prop :=
  ∀ y d, s y = some d → env y < bound T.n d ∧ (d = .F → T.F.isSome)

theorem iff_of_beq {a b u : Nat} {l : List Nat} (h : (a == b) = l.contains u) : a = b ↔ u ∈ l := by
  have := congrArg (· = true) h
  simpa [List.contains_iff_mem] using this

theorem contains_of_iff {a b u : Nat} {l : List Nat} (h : a = b ↔ u ∈ l) : (a == b) = l.contains u := by
  cases hl : l.contains u <;> simp_all [List.contains_iff_mem]

theorem bounds_frame {T : Tables} {s : Scope} {env env' : Env} (hb : Bounds T s env) (hf : Frame s env env') :
    Bounds T s env' := by
  intro y d hy
  rw [hf y (by simp [hy])]
  exact hb y d hy

section
variable {T : Tables} (hs : T.sound = true)
include hs

theorem sound_parts :
    T.full = 2 ^ T.n - 1 ∧ T.X = List.range T.n ∧ T.S = List.range (2 ^ T.n) ∧
    T.C = T.O.map T.space.compl ∧ (∀ o ∈ T.O, o < 2 ^ T.n) ∧
    (∀ u < 2 ^ T.n, T.interior.getD u 0 = T.space.inside u ∧ T.interior.getD u 0 < 2 ^ T.n ∧
      ((T.interior.getD u 0 = u) ↔ u ∈ T.O) ∧
      ((T.interior.getD (T.full ^^^ u) 0 = T.full ^^^ u) ↔ u ∈ T.C)) ∧
    (∀ F, T.F = some F → F = List.range (2 ^ 2 ^ T.n) ∧
      ∀ f < 2 ^ 2 ^ T.n, T.unions.getD f 0 = unionFold T.space f ∧ T.unions.getD f 0 < 2 ^ T.n) := by
  unfold Tables.sound at hs
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, fun u hu => ?_, fun F hF => ?_⟩
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h6 u hu
    exact ⟨a, b, iff_of_beq c, iff_of_beq d⟩
  · rw [hF] at h7
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h7
    exact ⟨h7.1, fun f hf => h7.2 f (h7.1 ▸ List.mem_range.2 hf)⟩

theorem full_lt : T.full < 2 ^ T.n := by
  rw [(sound_parts hs).1]; have := Nat.two_pow_pos T.n; omega

theorem compl_eq (u : Nat) : T.space.compl u = T.full ^^^ u := by
  simp [Space.compl, Space.full, Tables.space, (sound_parts hs).1]

/-- Valori dei termini: entro `2 ^ n` e uguali a `Term.val`. -/
theorem term_valT (s : Scope) (env : Env) (hb : Bounds T s env) :
    ∀ t : Term, t.ok s = true → valT T env t = t.val T.space env ∧ valT T env t < 2 ^ T.n := by
  obtain ⟨-, -, -, -, -, hint, huni⟩ := sound_parts hs
  intro t
  induction t with
  | var x =>
    intro h
    unfold Term.ok isSet at h
    refine ⟨rfl, ?_⟩
    cases hx : s x with
    | none => simp [hx] at h
    | some d => have := (hb x d hx).1; cases d <;> simp_all [bound, valT]
  | sing x =>
    intro h
    simp only [Term.ok, beq_iff_eq] at h
    have := (hb x .X h).1
    refine ⟨rfl, ?_⟩
    simp only [valT, Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_of_lt (by decide) (by simpa [bound] using this)
  | unionF f =>
    intro h
    simp only [Term.ok, beq_iff_eq] at h
    obtain ⟨hf, hF⟩ := hb f .F h
    cases hT : T.F with
    | none => simp [hT] at hF
    | some F =>
      obtain ⟨-, hu⟩ := huni F hT
      exact ⟨(hu _ hf).1, (hu _ hf).2⟩
  | neg a ha =>
    intro h
    obtain ⟨e1, b1⟩ := ha h
    exact ⟨by simp [valT, Term.val, e1, compl_eq hs], Nat.xor_lt_two_pow (full_lt hs) b1⟩
  | interior a ha =>
    intro h
    obtain ⟨e1, b1⟩ := ha h
    exact ⟨by simp only [valT, Term.val]; rw [(hint _ b1).1, e1], (hint _ b1).2.1⟩
  | cl a ha =>
    intro h
    obtain ⟨e1, b1⟩ := ha h
    have b2 := Nat.xor_lt_two_pow (full_lt hs) b1
    exact ⟨by simp only [valT, Term.val]; rw [(hint _ b2).1, e1, compl_eq hs, compl_eq hs],
      Nat.xor_lt_two_pow (full_lt hs) (hint _ b2).2.1⟩
  | meet a b ha hb' =>
    intro h
    simp only [Term.ok, Bool.and_eq_true] at h
    obtain ⟨e1, b1⟩ := ha h.1
    obtain ⟨e2, b2⟩ := hb' h.2
    exact ⟨by simp [valT, Term.val, e1, e2], Nat.and_lt_two_pow _ b2⟩
  | join a b ha hb' =>
    intro h
    simp only [Term.ok, Bool.and_eq_true] at h
    obtain ⟨e1, b1⟩ := ha h.1
    obtain ⟨e2, b2⟩ := hb' h.2
    exact ⟨by simp [valT, Term.val, e1, e2], Nat.or_lt_two_pow b1 b2⟩

theorem atom_runT (s : Scope) (env : Env) (hb : Bounds T s env) (a : Atom) (h : a.ok s = true) :
    runT T env a = a.run T.space env := by
  obtain ⟨-, -, -, hC, -, hint, -⟩ := sound_parts hs
  have ht := term_valT hs s env hb
  cases a with
  | eq x y => rfl
  | mem x a =>
    simp only [Atom.ok, Bool.and_eq_true] at h
    simp [runT, Atom.run, (ht a h.2).1]
  | member a f =>
    simp only [Atom.ok, Bool.and_eq_true] at h
    simp [runT, Atom.run, (ht a h.1).1]
  | sub a b =>
    simp only [Atom.ok, Bool.and_eq_true] at h
    simp [runT, Atom.run, (ht a h.1).1, (ht b h.2).1]
  | disj a b =>
    simp only [Atom.ok, Bool.and_eq_true] at h
    simp [runT, Atom.run, (ht a h.1).1, (ht b h.2).1]
  | same a b =>
    simp only [Atom.ok, Bool.and_eq_true] at h
    simp [runT, Atom.run, (ht a h.1).1, (ht b h.2).1]
  | opened a =>
    simp only [Atom.ok] at h
    obtain ⟨e1, b1⟩ := ht a h
    simp only [runT, Atom.run]
    rw [contains_of_iff (hint _ b1).2.2.1, e1]; rfl
  | closed a =>
    simp only [Atom.ok] at h
    obtain ⟨e1, b1⟩ := ht a h
    simp only [runT, Atom.run]
    rw [contains_of_iff (hint _ b1).2.2.2, e1, hC]; rfl

theorem dom_spec {d : Dom} {vs : List Nat} (h : T.dom d = some vs) :
    vs = T.space.domain d ∧ ∀ v ∈ vs, v < bound T.n d ∧ (d = .F → T.F.isSome) := by
  obtain ⟨-, hX, hS, hC, hO, -, hF⟩ := sound_parts hs
  cases d with
  | X => simp [Tables.dom] at h; subst h; exact ⟨by simp [hX, Space.domain, Tables.space], by simp [hX, bound]⟩
  | S => simp [Tables.dom] at h; subst h; exact ⟨by simp [hS, Space.domain, Tables.space], by simp [hS, bound]⟩
  | O => simp [Tables.dom] at h; subst h; exact ⟨by simp [Space.domain, Tables.space], fun v hv => ⟨hO v hv, by simp⟩⟩
  | C =>
    simp [Tables.dom] at h; subst h
    refine ⟨by simp [hC, Space.domain, Tables.space], fun v hv => ⟨?_, by simp⟩⟩
    rw [hC] at hv
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hv
    rw [compl_eq hs]; exact Nat.xor_lt_two_pow (full_lt hs) (hO o ho)
  | F =>
    simp only [Tables.dom] at h
    obtain ⟨e, -⟩ := hF vs h
    subst e
    exact ⟨by simp [Space.domain, Tables.space], fun v hv => ⟨by simpa [bound] using hv, fun _ => by simp [h]⟩⟩

omit hs in
theorem scanT_spec (s : Scope) (x : String) (d : Dom) (a : Formula) (all : Bool)
    (hx : (s x).isNone = true) (ha : a.ok (bind s x (some d)) = true)
    (body : ∀ env r, Bounds T (bind s x (some d)) env → execT T a env = some r → r = exec T.space a env) :
    ∀ (vs : List Nat), (∀ v ∈ vs, v < bound T.n d ∧ (d = .F → T.F.isSome)) →
    ∀ env r, Bounds T s env → scanT all x (execT T a) vs env = some r →
      r = scan all x (exec T.space a) vs env := by
  intro vs
  induction vs with
  | nil => intro _ env r _ h; simp [scanT] at h; simp [scan, h]
  | cons v vs ih =>
    intro hv env r hb h
    have hb1 : Bounds T (bind s x (some d)) (bind env x v) := by
      intro y e hy
      by_cases hyx : y = x
      · subst hyx; simp [Core.bind] at hy; subst hy; simpa [Core.bind] using hv v (by simp)
      · simp [Core.bind, hyx] at hy ⊢; exact hb y e hy
    simp only [scanT] at h
    cases hr : execT T a (bind env x v) with
    | none => simp [hr] at h
    | some q =>
      rw [hr] at h
      have hq := body _ _ hb1 hr
      subst hq
      have hfr := (exec_correct T.space a _ (bind env x v) (bind env x v) ha (fun _ _ => rfl)).2
      have hb2 : Bounds T s (exec T.space a (bind env x v)).2 := by
        intro y e hy
        have hyx : y ≠ x := by intro h; subst h; simp [hy] at hx
        have := hfr y (by simp [Core.bind, hyx, hy])
        rw [this]; simpa [Core.bind, hyx] using hb y e hy
      simp only [scan]
      by_cases hc : (exec T.space a (bind env x v)).1 = all
      · simp only [hc, if_true] at h ⊢
        exact ih (fun w hw => hv w (by simp [hw])) _ _ hb2 h
      · simp only [hc, if_false, Option.some.injEq] at h ⊢
        exact h.symm

/-- Ogni esito booleano di `execT` coincide con `Mutable.exec` sullo spazio delle tabelle. -/
theorem execT_correct : ∀ (f : Formula) (s : Scope) (env : Env) (r : Bool × Env),
    f.ok s = true → Bounds T s env → execT T f env = some r → r = exec T.space f env := by
  intro f
  induction f with
  | atom a =>
    intro s env r h hb hr
    simp only [execT, Option.some.injEq] at hr
    subst hr; simp [exec, atom_runT hs s env hb a h]
  | neg a ha =>
    intro s env r h hb hr
    cases h1 : execT T a env with
    | none => simp [execT, h1] at hr
    | some q => simp [execT, h1] at hr; subst hr; simp [exec, ha s env q h hb h1]
  | conj a b ha hb' =>
    intro s env r h hb hr
    simp only [Formula.ok, Bool.and_eq_true] at h
    cases h1 : execT T a env with
    | none => simp [execT, h1] at hr
    | some q =>
      have e1 := ha s env q h.1 hb h1
      have fr := (exec_correct T.space a s env env h.1 (fun _ _ => rfl)).2
      subst e1
      simp only [execT, h1, Option.some_bind] at hr
      simp only [exec]
      cases hq1 : (exec T.space a env).1 <;> simp only [hq1, if_true, if_false, Bool.false_eq_true] at hr ⊢ <;>
        first
        | (simp only [Option.some.injEq] at hr; exact hr.symm)
        | exact hb' s _ r h.2 (bounds_frame hb fr) hr
  | disj a b ha hb' =>
    intro s env r h hb hr
    simp only [Formula.ok, Bool.and_eq_true] at h
    cases h1 : execT T a env with
    | none => simp [execT, h1] at hr
    | some q =>
      have e1 := ha s env q h.1 hb h1
      have fr := (exec_correct T.space a s env env h.1 (fun _ _ => rfl)).2
      subst e1
      simp only [execT, h1, Option.some_bind] at hr
      simp only [exec]
      cases hq1 : (exec T.space a env).1 <;> simp only [hq1, if_true, if_false, Bool.false_eq_true] at hr ⊢ <;>
        first
        | (simp only [Option.some.injEq] at hr; exact hr.symm)
        | exact hb' s _ r h.2 (bounds_frame hb fr) hr
  | imp a b ha hb' =>
    intro s env r h hb hr
    simp only [Formula.ok, Bool.and_eq_true] at h
    cases h1 : execT T a env with
    | none => simp [execT, h1] at hr
    | some q =>
      have e1 := ha s env q h.1 hb h1
      have fr := (exec_correct T.space a s env env h.1 (fun _ _ => rfl)).2
      subst e1
      simp only [execT, h1, Option.some_bind] at hr
      simp only [exec]
      cases hq1 : (exec T.space a env).1 <;> simp only [hq1, if_true, if_false, Bool.false_eq_true] at hr ⊢ <;>
        first
        | (simp only [Option.some.injEq] at hr; exact hr.symm)
        | exact hb' s _ r h.2 (bounds_frame hb fr) hr
  | iff a b ha hb' =>
    intro s env r h hb hr
    simp only [Formula.ok, Bool.and_eq_true] at h
    cases h1 : execT T a env with
    | none => simp [execT, h1] at hr
    | some q =>
      have e1 := ha s env q h.1 hb h1
      have fr := (exec_correct T.space a s env env h.1 (fun _ _ => rfl)).2
      simp only [execT, h1, Option.some_bind] at hr
      cases h2 : execT T b q.2 with
      | none => simp [h2] at hr
      | some p =>
        subst e1
        have e2 := hb' s _ p h.2 (bounds_frame hb fr) h2
        subst e2
        simp [h2] at hr; subst hr
        simp [exec]
  | univ x d a ha =>
    intro s env r h hb hr
    simp only [Formula.ok, Bool.and_eq_true] at h
    cases hd : T.dom d with
    | none => simp [execT, hd] at hr
    | some vs =>
      obtain ⟨rfl, hv⟩ := dom_spec hs hd
      simp only [execT, hd, Option.bind_some] at hr
      exact scanT_spec s x d a true h.1 h.2 (fun env r hb => ha _ env r h.2 hb) _ hv env r hb hr
  | exist x d a ha =>
    intro s env r h hb hr
    simp only [Formula.ok, Bool.and_eq_true] at h
    cases hd : T.dom d with
    | none => simp [execT, hd] at hr
    | some vs =>
      obtain ⟨rfl, hv⟩ := dom_spec hs hd
      simp only [execT, hd, Option.bind_some] at hr
      exact scanT_spec s x d a false h.1 h.2 (fun env r hb => ha _ env r h.2 hb) _ hv env r hb hr

/-- Formule chiuse: un esito booleano di `execT` è `Core.run`. -/
theorem decideT_closed (f : Formula) (h : f.ok (fun _ => none) = true) (env : Env) (r : Bool × Env)
    (hr : execT T f env = some r) : r.1 = f.run T.space (fun _ => 0) := by
  rw [execT_correct hs f _ env r h (fun _ _ hy => by simp at hy) hr]
  exact decide_closed T.space f h env

end

#print axioms decideT_closed

end MDA.Tables
