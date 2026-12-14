import Core
/-!
P0.3 · validate di engine.js.

`Tree` rappresenta l'albero prodotto da parse: una foglia è un simbolo,
un nodo è un array il cui primo elemento è l'operatore. Gli array vuoti,
quelli con più di quattro elementi e quelli con un operatore non testuale
diventano `other`: validate li rifiuta sempre.

`check` riproduce il controllo di tipo di validate senza generatori e
senza i limiti di dimensione, di profondità, di numero di quantificatori
e senza l'espressione regolare sul nome legato. Questi limiti rendono
validate più restrittivo di `check`, quindi ogni albero accettato da
validate è accettato da `check`. `formula` e `term` riproducono la
traduzione `syntax` di certificate.js.

Teorema principale: se `check` accetta un albero come proposizione nello
scope vuoto, la traduzione esiste e soddisfa `Formula.ok`.
-/
namespace MDA.Validate
open MDA.Core

inductive Tree where
 | leaf (x : String)
 | n1 (op : String) (a : Tree)
 | n2 (op : String) (a b : Tree)
 | n3 (op : String) (a b c : Tree)
 | other
deriving Repr

inductive Ty | p | s | f | b
deriving DecidableEq, Repr

def tyOf : Dom → Ty
 | .X => .p | .F => .f | .S => .s | .O => .s | .C => .s

def dom : String → Option Dom
 | "X" => some .X | "S" => some .S | "O" => some .O | "C" => some .C | "F" => some .F
 | _ => none

inductive Op1 | not | opened | closed | cl | int | neg | sing | union
inductive Op2 | and | or | imp | iff | mem | eq | member | sub | disj | same | meet | join

def op1 : String → Option Op1
 | "not" => some .not | "open" => some .opened | "closed" => some .closed
 | "cl" => some .cl | "int" => some .int | "neg" => some .neg
 | "sing" => some .sing | "@union" => some .union | _ => none

def op2 : String → Option Op2
 | "and" => some .and | "or" => some .or | "imp" => some .imp | "iff" => some .iff
 | "in" => some .mem | "eq" => some .eq | "@member" => some .member
 | "sub" => some .sub | "disj" => some .disj | "same" => some .same
 | "meet" => some .meet | "join" => some .join | _ => none

/-- Tabelle `operators` e `ret` di engine.js. -/
def sig1 : Op1 → Ty → Option Ty
 | .not, .b => some .b
 | .opened, .s | .closed, .s => some .b
 | .cl, .s | .int, .s | .neg, .s => some .s
 | .sing, .p => some .s
 | .union, .f => some .s
 | _, _ => none

def sig2 : Op2 → Ty → Ty → Option Ty
 | .and, .b, .b | .or, .b, .b | .imp, .b, .b | .iff, .b, .b => some .b
 | .mem, .p, .s => some .b
 | .eq, .p, .p => some .b
 | .member, .s, .f => some .b
 | .sub, .s, .s | .disj, .s, .s | .same, .s, .s => some .b
 | .meet, .s, .s | .join, .s, .s => some .s
 | _, _, _ => none

def quant (op : String) : Bool := op == "all" || op == "ex"

/-- Il controllo di tipo di validate; lo scope dà il tipo delle variabili legate. -/
def check (s : Scope) : Tree → Option Ty
 | .leaf x => (s x).map tyOf
 | .n1 op a => do sig1 (← op1 op) (← check s a)
 | .n2 op a b => do sig2 (← op2 op) (← check s a) (← check s b)
 | .n3 op (.leaf x) (.leaf k) body =>
   if quant op then
     match dom k with
     | some d =>
       if (s x).isNone && check (bind s x (some d)) body == some .b then some .b else none
     | none => none
   else none
 | _ => none

/-- La funzione set di certificate.syntax. -/
def term : Tree → Option Term
 | .leaf x => some (.var x)
 | .n1 op a =>
   match op1 op, a with
   | some .sing, .leaf x => some (.sing x)
   | some .union, .leaf x => some (.unionF x)
   | some .neg, a => (term a).map .neg
   | some .int, a => (term a).map .interior
   | some .cl, a => (term a).map .cl
   | _, _ => none
 | .n2 op a b =>
   match op2 op with
   | some .meet => do pure (.meet (← term a) (← term b))
   | some .join => do pure (.join (← term a) (← term b))
   | _ => none
 | _ => none

/-- certificate.syntax. -/
def formula : Tree → Option Formula
 | .n1 op a =>
   match op1 op with
   | some .not => (formula a).map .neg
   | some .opened => (term a).map (.atom ∘ .opened)
   | some .closed => (term a).map (.atom ∘ .closed)
   | _ => none
 | .n2 op a b =>
   match op2 op, a, b with
   | some .and, a, b => do pure (.conj (← formula a) (← formula b))
   | some .or, a, b => do pure (.disj (← formula a) (← formula b))
   | some .imp, a, b => do pure (.imp (← formula a) (← formula b))
   | some .iff, a, b => do pure (.iff (← formula a) (← formula b))
   | some .mem, .leaf x, b => (term b).map (fun u => .atom (.mem x u))
   | some .eq, .leaf x, .leaf y => some (.atom (.eq x y))
   | some .member, a, .leaf f => (term a).map (fun u => .atom (.member u f))
   | some .sub, a, b => do pure (.atom (.sub (← term a) (← term b)))
   | some .disj, a, b => do pure (.atom (.disj (← term a) (← term b)))
   | some .same, a, b => do pure (.atom (.same (← term a) (← term b)))
   | _, _, _ => none
 | .n3 op (.leaf x) (.leaf k) b =>
   if op = "all" then do pure (.univ x (← dom k) (← formula b))
   else if op = "ex" then do pure (.exist x (← dom k) (← formula b))
   else none
 | _ => none

theorem isSet_tyOf {s : Scope} {x : String} {d : Dom} (h : s x = some d) (ht : tyOf d = .s) :
    isSet s x = true := by
  cases d <;> simp_all [isSet, tyOf]

theorem check_n1 {s : Scope} {op : String} {a : Tree} {τ : Ty} (h : check s (.n1 op a) = some τ) :
    ∃ o σ, op1 op = some o ∧ check s a = some σ ∧ sig1 o σ = some τ := by
  simp only [check] at h
  cases h1 : op1 op <;> cases h2 : check s a <;> simp [h1, h2] at h
  exact ⟨_, _, rfl, rfl, h⟩

theorem check_n2 {s : Scope} {op : String} {a b : Tree} {τ : Ty} (h : check s (.n2 op a b) = some τ) :
    ∃ o σ ρ, op2 op = some o ∧ check s a = some σ ∧ check s b = some ρ ∧ sig2 o σ ρ = some τ := by
  simp only [check] at h
  cases h1 : op2 op <;> cases h2 : check s a <;> cases h3 : check s b <;> simp [h1, h2, h3] at h
  exact ⟨_, _, _, rfl, rfl, rfl, h⟩

theorem check_n3 {s : Scope} {op : String} {a b c : Tree} {τ : Ty} (h : check s (.n3 op a b c) = some τ) :
    ∃ x k d, a = .leaf x ∧ b = .leaf k ∧ quant op = true ∧ dom k = some d ∧ s x = none ∧
      check (bind s x (some d)) c = some .b ∧ τ = .b := by
  match a, b with
  | .leaf x, .leaf k =>
    simp only [check] at h
    cases hq : quant op <;> simp [hq] at h
    cases hd : dom k <;> simp [hd] at h
    cases hx : s x <;> simp [hx] at h
    exact ⟨x, k, _, rfl, rfl, rfl, hd, hx, h.1, h.2.symm⟩
  | .leaf _, .n1 .. | .leaf _, .n2 .. | .leaf _, .n3 .. | .leaf _, .other
  | .n1 .., _ | .n2 .., _ | .n3 .., _ | .other, _ => simp [check] at h

/-- Solo le variabili hanno tipo punto o famiglia. -/
theorem leaf_of {s : Scope} {t : Tree} {τ : Ty} (h : check s t = some τ) (hτ : τ = .p ∨ τ = .f) :
    ∃ x d, t = .leaf x ∧ s x = some d ∧ tyOf d = τ := by
  match t with
  | .leaf x =>
    cases hx : s x <;> simp [check, hx] at h
    exact ⟨x, _, rfl, hx, h⟩
  | .n1 .. =>
    obtain ⟨o, σ, -, -, h⟩ := check_n1 h
    rcases hτ with rfl | rfl <;> cases o <;> cases σ <;> simp [sig1] at h
  | .n2 .. =>
    obtain ⟨o, σ, ρ, -, -, -, h⟩ := check_n2 h
    rcases hτ with rfl | rfl <;> cases o <;> cases σ <;> cases ρ <;> simp [sig2] at h
  | .n3 .. =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := check_n3 h
    simp at hτ
  | .other => simp [check] at h

theorem term_ok {s : Scope} : ∀ {t : Tree}, check s t = some .s →
    ∃ u, term t = some u ∧ u.ok s = true
 | .leaf x, h => by
   cases hx : s x with
   | none => simp [check, hx] at h
   | some d => exact ⟨.var x, rfl, isSet_tyOf hx (by simpa [check, hx] using h)⟩
 | .n1 op a, h => by
   obtain ⟨o, σ, h1, h2, h3⟩ := check_n1 h
   cases o <;> cases σ <;> simp [sig1] at h3
   · obtain ⟨u, hu, ok⟩ := term_ok h2; exact ⟨.cl u, by simp [term, h1, hu], ok⟩
   · obtain ⟨u, hu, ok⟩ := term_ok h2; exact ⟨.interior u, by simp [term, h1, hu], ok⟩
   · obtain ⟨u, hu, ok⟩ := term_ok h2; exact ⟨.neg u, by simp [term, h1, hu], ok⟩
   · obtain ⟨x, d, rfl, hx, hd⟩ := leaf_of h2 (.inl rfl)
     cases d <;> simp [tyOf] at hd
     exact ⟨.sing x, by simp [term, h1], by simp [Term.ok, hx]⟩
   · obtain ⟨x, d, rfl, hx, hd⟩ := leaf_of h2 (.inr rfl)
     cases d <;> simp [tyOf] at hd
     exact ⟨.unionF x, by simp [term, h1], by simp [Term.ok, hx]⟩
 | .n2 op a b, h => by
   obtain ⟨o, σ, ρ, h1, h2, h3, h4⟩ := check_n2 h
   cases o <;> cases σ <;> cases ρ <;> simp [sig2] at h4
   · obtain ⟨u, hu, ok⟩ := term_ok h2; obtain ⟨v, hv, ok'⟩ := term_ok h3
     exact ⟨.meet u v, by simp [term, h1, hu, hv], by simp [Term.ok, ok, ok']⟩
   · obtain ⟨u, hu, ok⟩ := term_ok h2; obtain ⟨v, hv, ok'⟩ := term_ok h3
     exact ⟨.join u v, by simp [term, h1, hu, hv], by simp [Term.ok, ok, ok']⟩
 | .n3 .., h => by obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := check_n3 h; cases h
 | .other, h => by simp [check] at h

/-- Ogni albero che supera il controllo di tipo come proposizione si traduce
in una formula che soddisfa `Formula.ok` nello stesso scope. -/
theorem formula_ok : ∀ {t : Tree} {s : Scope}, check s t = some .b →
    ∃ f, formula t = some f ∧ f.ok s = true
 | .leaf x, s, h => by
   cases hx : s x with
   | none => simp [check, hx] at h
   | some d => cases d <;> simp [check, hx, tyOf] at h
 | .n1 op a, s, h => by
   obtain ⟨o, σ, h1, h2, h3⟩ := check_n1 h
   cases o <;> cases σ <;> simp [sig1] at h3
   · obtain ⟨f, hf, ok⟩ := formula_ok h2; exact ⟨.neg f, by simp [formula, h1, hf], ok⟩
   · obtain ⟨u, hu, ok⟩ := term_ok h2
     exact ⟨.atom (.opened u), by simp [formula, h1, hu], by simpa [Formula.ok, Atom.ok] using ok⟩
   · obtain ⟨u, hu, ok⟩ := term_ok h2
     exact ⟨.atom (.closed u), by simp [formula, h1, hu], by simpa [Formula.ok, Atom.ok] using ok⟩
 | .n2 op a b, s, h => by
   obtain ⟨o, σ, ρ, h1, h2, h3, h4⟩ := check_n2 h
   cases o <;> cases σ <;> cases ρ <;> simp [sig2] at h4
   · obtain ⟨f, hf, ok⟩ := formula_ok h2; obtain ⟨g, hg, ok'⟩ := formula_ok h3
     exact ⟨.conj f g, by simp [formula, h1, hf, hg], by simp [Formula.ok, ok, ok']⟩
   · obtain ⟨f, hf, ok⟩ := formula_ok h2; obtain ⟨g, hg, ok'⟩ := formula_ok h3
     exact ⟨.disj f g, by simp [formula, h1, hf, hg], by simp [Formula.ok, ok, ok']⟩
   · obtain ⟨f, hf, ok⟩ := formula_ok h2; obtain ⟨g, hg, ok'⟩ := formula_ok h3
     exact ⟨.imp f g, by simp [formula, h1, hf, hg], by simp [Formula.ok, ok, ok']⟩
   · obtain ⟨f, hf, ok⟩ := formula_ok h2; obtain ⟨g, hg, ok'⟩ := formula_ok h3
     exact ⟨.iff f g, by simp [formula, h1, hf, hg], by simp [Formula.ok, ok, ok']⟩
   · obtain ⟨x, d, rfl, hx, hd⟩ := leaf_of h2 (.inl rfl)
     cases d <;> simp [tyOf] at hd
     obtain ⟨u, hu, ok⟩ := term_ok h3
     exact ⟨.atom (.mem x u), by simp [formula, h1, hu], by simp [Formula.ok, Atom.ok, hx, ok]⟩
   · obtain ⟨x, d, rfl, hx, hd⟩ := leaf_of h2 (.inl rfl)
     obtain ⟨y, e, rfl, hy, he⟩ := leaf_of h3 (.inl rfl)
     cases d <;> simp [tyOf] at hd
     cases e <;> simp [tyOf] at he
     exact ⟨.atom (.eq x y), by simp [formula, h1], by simp [Formula.ok, Atom.ok, hx, hy]⟩
   · obtain ⟨u, hu, ok⟩ := term_ok h2
     obtain ⟨y, e, rfl, hy, he⟩ := leaf_of h3 (.inr rfl)
     cases e <;> simp [tyOf] at he
     exact ⟨.atom (.member u y), by simp [formula, h1, hu], by simp [Formula.ok, Atom.ok, hy, ok]⟩
   · obtain ⟨u, hu, ok⟩ := term_ok h2; obtain ⟨v, hv, ok'⟩ := term_ok h3
     exact ⟨.atom (.sub u v), by simp [formula, h1, hu, hv], by simp [Formula.ok, Atom.ok, ok, ok']⟩
   · obtain ⟨u, hu, ok⟩ := term_ok h2; obtain ⟨v, hv, ok'⟩ := term_ok h3
     exact ⟨.atom (.disj u v), by simp [formula, h1, hu, hv], by simp [Formula.ok, Atom.ok, ok, ok']⟩
   · obtain ⟨u, hu, ok⟩ := term_ok h2; obtain ⟨v, hv, ok'⟩ := term_ok h3
     exact ⟨.atom (.same u v), by simp [formula, h1, hu, hv], by simp [Formula.ok, Atom.ok, ok, ok']⟩
 | .n3 op a b c, s, h => by
   obtain ⟨x, k, d, rfl, rfl, hq, hd, hx, hc, -⟩ := check_n3 h
   obtain ⟨f, hf, ok⟩ := formula_ok hc
   simp [quant] at hq
   rcases hq with rfl | rfl
   · exact ⟨.univ x d f, by simp [formula, hd, hf], by simp [Formula.ok, hx, ok]⟩
   · exact ⟨.exist x d f, by simp [formula, hd, hf], by simp [Formula.ok, hx, ok]⟩
 | .other, _, h => by simp [check] at h

/-- Radice di validate: scope vuoto. -/
theorem validate_ok {t : Tree} (h : check (fun _ => none) t = some .b) :
    ∃ f, formula t = some f ∧ f.ok (fun _ => none) = true := formula_ok h


#print axioms validate_ok
end MDA.Validate
