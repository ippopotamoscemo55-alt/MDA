import Tables
import Budget
/-!
P0.3 · budget di visite composto con le tabelle.

`decide` decrementa `budget.left` a ogni chiamata di `ev` e solleva LIMIT
quando scende sotto zero. `execTB` aggiunge a `Tables.execT` lo stesso
contatore, con i costi di `Budget.compile`: uno per connettivo o quantificatore
e `Budget.atomCost` per un atomo. `none` rappresenta LIMIT, sia per budget
esaurito sia per famiglie assenti.

Teorema `budget_sound`: un esito con budget coincide con l'esito senza budget.
Con `Tables.decideT_closed` ogni booleano restituito da `decide` su tabelle
valide e formula chiusa ben tipata è `Core.run`. Il conteggio esatto delle
visite resta in Budget.lean e budget_conformance.js; qui serve solo che il
budget possa interrompere, non cambiare, il risultato.
-/
namespace MDA.Visits
open MDA.Core MDA.Mutable MDA.Tables

def pay (n fuel : Nat) : Option Nat := if n ≤ fuel then some (fuel - n) else none

def scanB (all : Bool) (x : String) (body : Env → Nat → Option (Bool × Env × Nat)) :
    List Nat → Env → Nat → Option (Bool × Env × Nat)
  | [], env, k => some (all, env, k)
  | v :: vs, env, k =>
    match body (bind env x v) k with
    | none => none
    | some (b, env', k') => if b = all then scanB all x body vs env' k' else some (!all, env', k')

def execTB (T : Tables) : Formula → Env → Nat → Option (Bool × Env × Nat)
  | .atom a, env, k => (pay (Budget.atomCost a) k).map fun k' => (runT T env a, env, k')
  | .neg a, env, k => (pay 1 k).bind fun k => (execTB T a env k).map fun (b, e, k') => (!b, e, k')
  | .conj a b, env, k => (pay 1 k).bind fun k => (execTB T a env k).bind fun (x, e, k') =>
      if x then execTB T b e k' else some (false, e, k')
  | .disj a b, env, k => (pay 1 k).bind fun k => (execTB T a env k).bind fun (x, e, k') =>
      if x then some (true, e, k') else execTB T b e k'
  | .imp a b, env, k => (pay 1 k).bind fun k => (execTB T a env k).bind fun (x, e, k') =>
      if x then execTB T b e k' else some (true, e, k')
  | .iff a b, env, k => (pay 1 k).bind fun k => (execTB T a env k).bind fun (x, e, k') =>
      (execTB T b e k').map fun (y, e', k'') => (x == y, e', k'')
  | .univ x d a, env, k => (pay 1 k).bind fun k => (T.dom d).bind fun vs => scanB true x (execTB T a) vs env k
  | .exist x d a, env, k => (pay 1 k).bind fun k => (T.dom d).bind fun vs => scanB false x (execTB T a) vs env k

theorem scanB_sound (all : Bool) (x : String) (body : Env → Nat → Option (Bool × Env × Nat))
    (body' : Env → Option (Bool × Env))
    (h : ∀ env k b e k', body env k = some (b, e, k') → body' env = some (b, e)) :
    ∀ vs env k b e k', scanB all x body vs env k = some (b, e, k') →
      scanT all x body' vs env = some (b, e) := by
  intro vs
  induction vs with
  | nil => intro env k b e k' hr; simp [scanB] at hr; simp [scanT, hr]
  | cons v vs ih =>
    intro env k b e k' hr
    simp only [scanB] at hr
    split at hr
    · simp at hr
    · rename_i b1 e1 k1 hb
      simp only [scanT, h _ _ _ _ _ hb]
      split at hr
      · simp [*]; exact ih _ _ _ _ _ hr
      · simp_all

theorem budget_sound (T : Tables) : ∀ (f : Formula) (env : Env) (k : Nat) (b : Bool) (e : Env) (k' : Nat),
    execTB T f env k = some (b, e, k') → execT T f env = some (b, e) := by
  intro f
  induction f with
  | atom a =>
    intro env k b e k' h
    cases hp : pay (Budget.atomCost a) k <;> simp [execTB, hp] at h
    obtain ⟨rfl, rfl, -⟩ := h; rfl
  | neg a ha =>
    intro env k b e k' h
    cases hp : pay 1 k <;> simp only [execTB, hp, Option.none_bind, Option.some_bind] at h
    · cases h
    · rename_i k1
      cases h1 : execTB T a env k1 with
      | none => rw [h1] at h; cases h
      | some r =>
        obtain ⟨b1, e1, k2⟩ := r
        rw [h1] at h
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        simp [execT, ha _ _ _ _ _ h1]
  | conj a c ha hc | disj a c ha hc | imp a c ha hc =>
    intro env k b e k' h
    cases hp : pay 1 k <;> simp only [execTB, hp, Option.none_bind, Option.some_bind] at h
    · cases h
    · rename_i k1
      cases h1 : execTB T a env k1 with
      | none => rw [h1] at h; cases h
      | some r =>
        obtain ⟨b1, e1, k2⟩ := r
        simp only [h1, Option.some_bind] at h
        simp only [execT, ha _ _ _ _ _ h1, Option.some_bind]
        cases b1 <;> simp only [if_true, if_false, Bool.false_eq_true] at h ⊢ <;>
          first
          | exact hc _ _ _ _ _ h
          | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h; rfl)
  | iff a c ha hc =>
    intro env k b e k' h
    cases hp : pay 1 k <;> simp only [execTB, hp, Option.none_bind, Option.some_bind] at h
    · cases h
    · rename_i k1
      cases h1 : execTB T a env k1 with
      | none => rw [h1] at h; cases h
      | some r =>
        obtain ⟨b1, e1, k2⟩ := r
        simp only [h1, Option.some_bind] at h
        cases h2 : execTB T c e1 k2 with
        | none => rw [h2] at h; cases h
        | some q =>
          obtain ⟨b2, e2, k3⟩ := q
          rw [h2] at h
          simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          simp [execT, ha _ _ _ _ _ h1, hc _ _ _ _ _ h2]
  | univ x d a ha | exist x d a ha =>
    intro env k b e k' h
    cases hp : pay 1 k <;> simp only [execTB, hp, Option.none_bind, Option.some_bind] at h
    · cases h
    · cases hd : T.dom d with
      | none => simp [hd] at h
      | some vs =>
        simp only [hd, Option.some_bind] at h
        simp only [execT, hd, Option.some_bind]
        exact scanB_sound _ x _ _ (fun env k b e k' h => ha env k b e k' h) vs env _ b e k' h

/-- Esito di `decide` con tabelle valide, budget e formula chiusa ben tipata. -/
theorem decide_sound (T : Tables) (hs : T.sound = true) (f : Formula)
    (h : f.ok (fun _ => none) = true) (env : Env) (k : Nat) (b : Bool) (e : Env) (k' : Nat)
    (hr : execTB T f env k = some (b, e, k')) : b = f.run T.space (fun _ => 0) :=
  decideT_closed hs f h env (b, e) (budget_sound T f env k b e k' hr)

#print axioms decide_sound

end MDA.Visits
