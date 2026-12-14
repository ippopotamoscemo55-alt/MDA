/-!
P0.4 · parser di engine.js, livello dei token.

`parse` divide il testo in token con `/[^\s()]+|[()]/g` e costruisce un albero
per discesa ricorsiva: un simbolo diventa una foglia, una parentesi apre una
lista non vuota il cui primo elemento è un simbolo. `print` stampa una foglia
come il suo testo e una lista come `(` elementi separati da spazio `)`.

Qui `toks` è la sequenza di token di `print t` e `term` è il parser sui token,
con un contatore di passi al posto della ricorsione. Teorema `parse_toks`: su
ogni albero ben formato il parser ricostruisce l'albero dai token di `print`
e lascia intatto il resto. Ne segue `toks_injective`: due alberi ben formati
con lo stesso testo stampato sono uguali, quindi `Formula.text` dei certificati
identifica un solo albero.

Fuori dal modello: il passaggio dai caratteri ai token (Lex.lean), i limiti di
2400 caratteri e di 32 livelli, che possono solo rifiutare, e l'espansione delle
notazioni, che produce alberi senza nomi di notazione.
-/
namespace MDA.Parse

mutual
inductive Sx where
 | atom (s : String)
 | list (xs : Items)
inductive Items where
 | nil
 | cons (h : Sx) (t : Items)
end

inductive Tok | lp | rp | sym (s : String)
deriving DecidableEq

mutual
def toks : Sx → List Tok
 | .atom s => [.sym s]
 | .list xs => .lp :: itemToks xs ++ [.rp]
def itemToks : Items → List Tok
 | .nil => []
 | .cons h t => toks h ++ itemToks t
end

mutual
def size : Sx → Nat
 | .atom _ => 1
 | .list xs => itemsSize xs + 2
def itemsSize : Items → Nat
 | .nil => 1
 | .cons h t => size h + itemsSize t + 1
end

/- Ben formato: simboli ammessi, liste non vuote con un simbolo in testa. -/
mutual
def wf (ok : String → Bool) : Sx → Bool
 | .atom s => ok s
 | .list .nil => false
 | .list (.cons (.atom s) t) => ok s && itemsWf ok t
 | .list (.cons _ _) => false
def itemsWf (ok : String → Bool) : Items → Bool
 | .nil => true
 | .cons h t => wf ok h && itemsWf ok t
end

/- Discesa ricorsiva di `parse`; `ok` è il controllo dei simboli. -/
mutual
def term (ok : String → Bool) : Nat → List Tok → Option (Sx × List Tok)
 | 0, _ => none
 | _ + 1, .sym s :: r => if ok s then some (.atom s, r) else none
 | k + 1, .lp :: r =>
   match items ok k r with
   | some (.cons (.atom s) t, .rp :: r') => some (.list (.cons (.atom s) t), r')
   | _ => none
 | _ + 1, _ => none
def items (ok : String → Bool) : Nat → List Tok → Option (Items × List Tok)
 | 0, _ => none
 | _ + 1, [] => some (.nil, [])
 | _ + 1, .rp :: r => some (.nil, .rp :: r)
 | k + 1, ts =>
   match term ok k ts with
   | some (h, r) =>
     match items ok k r with
     | some (t, r') => some (.cons h t, r')
     | none => none
   | none => none
end

def Tok.notRp : Tok → Bool | .rp => false | _ => true

theorem head_notRp {ok} : ∀ (t : Sx) (r : List Tok), wf ok t = true → ∃ a rs, toks t ++ r = a :: rs ∧ a.notRp = true
 | .atom s, r, _ => ⟨.sym s, r, rfl, rfl⟩
 | .list xs, r, _ => ⟨.lp, itemToks xs ++ [.rp] ++ r, by simp [toks], rfl⟩

mutual
theorem term_toks (ok : String → Bool) : ∀ (t : Sx) (k : Nat) (r : List Tok),
    wf ok t = true → size t ≤ k → term ok k (toks t ++ r) = some (t, r)
 | .atom s, k + 1, r, h, _ => by simp [wf] at h; simp [toks, term, h]
 | .atom _, 0, _, _, hk => by simp [size] at hk
 | .list xs, 0, _, _, hk => by simp [size] at hk
 | .list .nil, _ + 1, _, h, _ => by simp [wf] at h
 | .list (.cons (.list _) _), _ + 1, _, h, _ => by simp [wf] at h
 | .list (.cons (.atom s) t), k + 1, r, h, hk => by
   simp only [wf, Bool.and_eq_true] at h
   have hi := items_toks ok (.cons (.atom s) t) k (.rp :: r)
     (by simp [itemsWf, wf, h.1, h.2]) (by simp [size] at hk ⊢; omega) (.inl (fun a rs h => by cases h; rfl))
   simp only [toks, List.cons_append, List.append_assoc, List.singleton_append]
   simp [term, hi]
theorem items_toks (ok : String → Bool) : ∀ (xs : Items) (k : Nat) (r : List Tok),
    itemsWf ok xs = true → itemsSize xs ≤ k → (∀ a rs, r = a :: rs → a = .rp) ∨ r = [] →
    items ok k (itemToks xs ++ r) = some (xs, r)
 | .nil, 0, _, _, hk, _ => by simp [itemsSize] at hk
 | .nil, k + 1, r, _, _, hr => by
   rcases hr with hr | rfl
   · cases r with
     | nil => simp [itemToks, items]
     | cons a rs => have := hr a rs rfl; subst this; simp [itemToks, items]
   · simp [itemToks, items]
 | .cons _ _, 0, _, _, hk, _ => by simp [itemsSize] at hk
 | .cons h t, k + 1, r, hw, hk, hr => by
   simp only [itemsWf, Bool.and_eq_true] at hw
   simp only [itemsSize] at hk
   have h1 := term_toks ok h k (itemToks t ++ r) hw.1 (by omega)
   have h2 := items_toks ok t k r hw.2 (by omega) hr
   obtain ⟨a, rs, ha, hn⟩ := head_notRp h (itemToks t ++ r) hw.1
   simp only [itemToks, List.append_assoc]
   rw [ha] at h1 ⊢
   cases a with
   | rp => simp [Tok.notRp] at hn
   | lp => simp [items, h1, h2]
   | sym s => simp [items, h1, h2]
end

/-- Il parser inverte la stampa sugli alberi ben formati. -/
theorem parse_toks (ok : String → Bool) (t : Sx) (h : wf ok t = true) :
    term ok (size t) (toks t) = some (t, []) := by
  simpa using term_toks ok t (size t) [] h (Nat.le_refl _)

theorem toks_injective (ok : String → Bool) (t u : Sx) (ht : wf ok t = true) (hu : wf ok u = true)
    (h : toks t = toks u) : t = u := by
  have a := term_toks ok t (size t + size u) [] ht (by omega)
  have b := term_toks ok u (size t + size u) [] hu (by omega)
  rw [List.append_nil] at a b
  rw [h, b] at a
  exact (Prod.mk.inj (Option.some.inj a)).1.symm

#print axioms toks_injective

end MDA.Parse
