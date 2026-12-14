import Core
/-!
# P0.3 · Ambiente mutabile di `engine.decide`

`studio/engine.js`, funzione `decide`, valuta un albero con una sola `Map`
condivisa. Un quantificatore esegue `env.set(x, v)` per ogni valore del dominio
e non ripristina il legame precedente, né alla fine del ciclo né all'arresto
anticipato. I connettivi valutano a cortocircuito (`&&`, `||`, implicazione),
mentre `iff` valuta entrambi gli argomenti.

`exec` modella esattamente questo comportamento: l'ambiente scorre attraverso
la valutazione e ogni scrittura resta visibile ai passi successivi. Il teorema
`exec_correct` dimostra che, per ogni formula che supera il controllo degli
ambiti `Formula.ok`, il valore coincide con `Formula.run` (ambiente funzionale,
`Core.bind`) e che le scritture non toccano alcun nome attivo nell'ambito di
partenza. Il controllo degli ambiti è ciò che rende sicuro il mancato
ripristino: `Formula.ok` vieta di quantificare su un nome già attivo, quindi un
nome riusato in rami disgiunti viene sempre riscritto prima di essere letto.

Fuori dal modello: il budget (Budget.lean), il limite delle famiglie oltre tre
punti, le operazioni bit a bit a 32 bit di JavaScript e la corrispondenza fra
questo programma Lean e il testo di `engine.js`, che resta una traduzione
manuale da rivedere.
-/
namespace MDA.Mutable
open MDA.Core

/-- Ciclo `for (const v of dom) { env.set(x, v); if (ev(z) !== all) return !all }; return all`. -/
def scan (all : Bool) (x : String) (body : Env → Bool × Env) : List Nat → Env → Bool × Env
 | [], env => (all, env)
 | v :: vs, env =>
   let r := body (bind env x v)
   if r.1 = all then scan all x body vs r.2 else (!all, r.2)

/-- Valutazione con un solo ambiente mutabile, come `engine.decide`. -/
def exec (m : Space) : Formula → Env → Bool × Env
 | .atom a, env => (a.run m env, env)
 | .neg a, env => let r := exec m a env; (!r.1, r.2)
 | .conj a b, env => let r := exec m a env; if r.1 then exec m b r.2 else (false, r.2)
 | .disj a b, env => let r := exec m a env; if r.1 then (true, r.2) else exec m b r.2
 | .imp a b, env => let r := exec m a env; if r.1 then exec m b r.2 else (true, r.2)
 | .iff a b, env => let r := exec m a env; let q := exec m b r.2; (r.1 == q.1, q.2)
 | .univ x d a, env => scan true x (exec m a) (m.domain d) env
 | .exist x d a, env => scan false x (exec m a) (m.domain d) env

/-- L'ambiente mutabile coincide con quello funzionale sui nomi attivi. -/
def Agree (s : Scope) (env e : Env) : Prop := ∀ y, (s y).isSome → env y = e y

/-- Le scritture non hanno modificato alcun nome attivo. -/
def Frame (s : Scope) (env env' : Env) : Prop := ∀ y, (s y).isSome → env' y = env y

theorem isSet_some {s : Scope} {x : String} (h : isSet s x = true) : (s x).isSome := by
  unfold isSet at h
  cases hx : s x <;> simp_all

theorem eqX_some {s : Scope} {x : String} {d : Dom} (h : (s x == some d) = true) : (s x).isSome := by
  cases hx : s x <;> simp_all

theorem term_agree (m : Space) (s : Scope) (env e : Env) (hag : Agree s env e) :
    ∀ t : Term, t.ok s = true → t.val m env = t.val m e := by
  intro t
  induction t with
  | var x => intro h; simp [Term.val, hag x (isSet_some h)]
  | sing x => intro h; simp [Term.val, hag x (eqX_some h)]
  | unionF f => intro h; simp [Term.val, hag f (eqX_some h)]
  | neg a ha => intro h; simp [Term.val, ha h]
  | interior a ha => intro h; simp [Term.val, ha h]
  | cl a ha => intro h; simp [Term.val, ha h]
  | meet a b ha hb =>
    intro h; simp only [Term.ok, Bool.and_eq_true] at h; simp [Term.val, ha h.1, hb h.2]
  | join a b ha hb =>
    intro h; simp only [Term.ok, Bool.and_eq_true] at h; simp [Term.val, ha h.1, hb h.2]

theorem atom_agree (m : Space) (s : Scope) (env e : Env) (hag : Agree s env e) (a : Atom)
    (h : a.ok s = true) : a.run m env = a.run m e := by
  have ht := term_agree m s env e hag
  cases a with
  | eq x y =>
    simp only [Atom.ok, Bool.and_eq_true] at h
    simp [Atom.run, hag x (eqX_some h.1), hag y (eqX_some h.2)]
  | mem x t =>
    simp only [Atom.ok, Bool.and_eq_true] at h
    simp [Atom.run, hag x (eqX_some h.1), ht t h.2]
  | member t f =>
    simp only [Atom.ok, Bool.and_eq_true] at h
    simp [Atom.run, hag f (eqX_some h.2), ht t h.1]
  | sub a b =>
    simp only [Atom.ok, Bool.and_eq_true] at h; simp [Atom.run, ht a h.1, ht b h.2]
  | disj a b =>
    simp only [Atom.ok, Bool.and_eq_true] at h; simp [Atom.run, ht a h.1, ht b h.2]
  | same a b =>
    simp only [Atom.ok, Bool.and_eq_true] at h; simp [Atom.run, ht a h.1, ht b h.2]
  | opened a => simp only [Atom.ok] at h; simp [Atom.run, ht a h]
  | closed a => simp only [Atom.ok] at h; simp [Atom.run, ht a h]

theorem agree_of_frame {s : Scope} {env env' e : Env} (ha : Agree s env e) (hf : Frame s env env') :
    Agree s env' e := fun y hy => (hf y hy).trans (ha y hy)

theorem frame_trans {s : Scope} {a b c : Env} (h1 : Frame s a b) (h2 : Frame s b c) : Frame s a c :=
  fun y hy => (h2 y hy).trans (h1 y hy)

/-- Il ciclo di un quantificatore: valore come `List.all`/`List.any` sull'ambiente
funzionale e nessuna modifica ai nomi attivi, anche con arresto anticipato. -/
theorem scan_spec (m : Space) (s : Scope) (x : String) (d : Dom) (a : Formula) (all : Bool)
    (hx : (s x).isNone = true)
    (body : ∀ env e, Agree (bind s x (some d)) env e →
      (exec m a env).1 = a.run m e ∧ Frame (bind s x (some d)) env (exec m a env).2) :
    ∀ (vs : List Nat) (env e : Env), Agree s env e →
      (scan all x (exec m a) vs env).1
        = (if all then vs.all (fun v => a.run m (bind e x v)) else vs.any (fun v => a.run m (bind e x v)))
      ∧ Frame s env (scan all x (exec m a) vs env).2 := by
  intro vs
  induction vs with
  | nil => intro env e _; cases all <;> simp [scan, Frame]
  | cons v vs ih =>
    intro env e hag
    have hag1 : Agree (bind s x (some d)) (bind env x v) (bind e x v) := by
      intro y hy
      by_cases hyx : y = x
      · simp [Core.bind, hyx]
      · have : (s y).isSome := by simpa [Core.bind, hyx] using hy
        simp [Core.bind, hyx, hag y this]
    obtain ⟨hval, hfr⟩ := body (bind env x v) (bind e x v) hag1
    -- Le scritture del corpo lasciano invariati i nomi attivi fuori da x.
    have hfr' : Frame s env (exec m a (bind env x v)).2 := by
      intro y hy
      have hyx : y ≠ x := by
        intro h; subst h; simp_all
      have hb : (bind s x (some d) y).isSome := by simpa [Core.bind, hyx] using hy
      simpa [Core.bind, hyx] using hfr y hb
    have hag2 := agree_of_frame hag hfr'
    obtain ⟨ihv, ihf⟩ := ih (exec m a (bind env x v)).2 e hag2
    cases all <;> cases hr : a.run m (bind e x v) <;>
      simp_all [scan, List.all_cons, List.any_cons, frame_trans hfr' ihf]

theorem exec_correct (m : Space) :
    ∀ (f : Formula) (s : Scope) (env e : Env), f.ok s = true → Agree s env e →
      (exec m f env).1 = f.run m e ∧ Frame s env (exec m f env).2 := by
  intro f
  induction f with
  | atom a =>
    intro s env e h hag
    exact ⟨atom_agree m s env e hag a h, fun _ _ => rfl⟩
  | neg a ha =>
    intro s env e h hag
    obtain ⟨v, fr⟩ := ha s env e h hag
    exact ⟨by simp [exec, Formula.run, v], fr⟩
  | conj a b ha hb =>
    intro s env e h hag
    simp only [Formula.ok, Bool.and_eq_true] at h
    obtain ⟨va, fa⟩ := ha s env e h.1 hag
    obtain ⟨vb, fb⟩ := hb s _ e h.2 (agree_of_frame hag fa)
    cases hr : (exec m a env).1
    · exact ⟨by simp [exec, Formula.run, hr, ← va], by simp [exec, hr, fa]⟩
    · exact ⟨by simp [exec, Formula.run, hr, ← va, vb], by simpa [exec, hr] using frame_trans fa fb⟩
  | disj a b ha hb =>
    intro s env e h hag
    simp only [Formula.ok, Bool.and_eq_true] at h
    obtain ⟨va, fa⟩ := ha s env e h.1 hag
    obtain ⟨vb, fb⟩ := hb s _ e h.2 (agree_of_frame hag fa)
    cases hr : (exec m a env).1
    · exact ⟨by simp [exec, Formula.run, hr, ← va, vb], by simpa [exec, hr] using frame_trans fa fb⟩
    · exact ⟨by simp [exec, Formula.run, hr, ← va], by simp [exec, hr, fa]⟩
  | imp a b ha hb =>
    intro s env e h hag
    simp only [Formula.ok, Bool.and_eq_true] at h
    obtain ⟨va, fa⟩ := ha s env e h.1 hag
    obtain ⟨vb, fb⟩ := hb s _ e h.2 (agree_of_frame hag fa)
    cases hr : (exec m a env).1
    · exact ⟨by simp [exec, Formula.run, hr, ← va], by simp [exec, hr, fa]⟩
    · exact ⟨by simp [exec, Formula.run, hr, ← va, vb], by simpa [exec, hr] using frame_trans fa fb⟩
  | iff a b ha hb =>
    intro s env e h hag
    simp only [Formula.ok, Bool.and_eq_true] at h
    obtain ⟨va, fa⟩ := ha s env e h.1 hag
    obtain ⟨vb, fb⟩ := hb s _ e h.2 (agree_of_frame hag fa)
    exact ⟨by simp [exec, Formula.run, ← va, vb], by simpa [exec] using frame_trans fa fb⟩
  | univ x d a ha =>
    intro s env e h hag
    simp only [Formula.ok, Bool.and_eq_true] at h
    have := scan_spec m s x d a true h.1 (fun env e hg => ha _ env e h.2 hg) (m.domain d) env e hag
    simpa [exec, Formula.run] using this
  | exist x d a ha =>
    intro s env e h hag
    simp only [Formula.ok, Bool.and_eq_true] at h
    have := scan_spec m s x d a false h.1 (fun env e hg => ha _ env e h.2 hg) (m.domain d) env e hag
    simpa [exec, Formula.run] using this

/-- Formula chiusa e ben tipata: il valutatore mutabile, partito da un ambiente
qualsiasi, restituisce `Formula.run` con l'ambiente iniziale di Core. -/
theorem decide_closed (m : Space) (f : Formula) (h : f.ok (fun _ => none) = true) (env : Env) :
    (exec m f env).1 = f.run m (fun _ => 0) :=
  (exec_correct m f (fun _ => none) env (fun _ => 0) h (fun _ hy => by simp at hy)).1

/-- Controllo negativo: senza il controllo degli ambiti il mancato ripristino
cambia il risultato. In `∀y ∃x ((∀x x = x) ∧ x = y)` il ciclo interno lascia
`x` all'ultimo punto, quindi la congiunzione legge il valore sbagliato. -/
def shadowed : Formula :=
  .univ "y" .X (.exist "x" .X (.conj (.univ "x" .X (.atom (.eq "x" "x"))) (.atom (.eq "x" "y"))))

def twoPoints : Space := ⟨2, [0, 3]⟩

theorem shadowed_rejected : shadowed.ok (fun _ => none) = false := by decide
theorem shadowed_functional : shadowed.run twoPoints (fun _ => 0) = true := by decide
theorem shadowed_mutable : (exec twoPoints shadowed (fun _ => 0)).1 = false := by decide

#print axioms exec_correct
#print axioms decide_closed
end MDA.Mutable
