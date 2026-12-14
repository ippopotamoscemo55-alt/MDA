import Parse
/-!
P0.4 · dai caratteri ai token.

`lex` riproduce l'espressione regolare `/[^\s()]+|[()]/g` di `parse`: ogni
parentesi è un token, ogni sequenza massimale di caratteri diversi da spazi e
parentesi è un simbolo, gli spazi separano. `printC` è `print` di engine.js:
una lista diventa `(` seguito dagli elementi separati da un solo spazio e `)`.

Teorema `lex_print`: se i simboli sono non vuoti e privi di spazi e parentesi,
`lex (printC t) = toks t`. Con `Parse.parse_toks` si ottiene `parse_print`: il
parser ricostruisce dal testo stampato lo stesso albero, quindi il testo
canonico di un certificato determina un solo albero.

`delim` considera spazi i soli caratteri ASCII di `Char.isWhitespace`; `\s` di
JavaScript ne comprende altri, che non compaiono nei simboli ammessi.
-/
namespace MDA.Lex
open MDA.Parse

def delim (c : Char) : Bool := c == '(' || c == ')' || c.isWhitespace

def flush (acc : List Char) (ts : List Tok) : List Tok :=
  if acc = [] then ts else .sym (String.mk acc) :: ts

def lexAux : List Char → List Char → List Tok
  | acc, [] => flush acc []
  | acc, c :: cs =>
    if c = '(' then flush acc (.lp :: lexAux [] cs)
    else if c = ')' then flush acc (.rp :: lexAux [] cs)
    else if c.isWhitespace then flush acc (lexAux [] cs)
    else lexAux (acc ++ [c]) cs

def lex (cs : List Char) : List Tok := lexAux [] cs

mutual
def printC : Sx → List Char
  | .atom s => s.toList
  | .list xs => '(' :: joinSp xs ++ [')']
def joinSp : Items → List Char
  | .nil => []
  | .cons h .nil => printC h
  | .cons h t => printC h ++ ' ' :: joinSp t
end

/- Simboli stampabili: non vuoti, senza spazi né parentesi. -/
def symOk (s : String) : Bool := !s.toList.isEmpty && s.toList.all (fun c => !delim c)

theorem run (acc s r : List Char) (h : s.all (fun c => !delim c) = true) :
    lexAux acc (s ++ r) = lexAux (acc ++ s) r := by
  induction s generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have h1 : c ≠ '(' := by intro e; subst e; simp [delim] at h
    have h2 : c ≠ ')' := by intro e; subst e; simp [delim] at h
    have h3 : c.isWhitespace = false := by
      cases hw : c.isWhitespace <;> simp_all [delim]
    simp only [List.cons_append, lexAux, h1, h2, h3, if_false, Bool.false_eq_true]
    rw [ih _ h.2]; simp

/-- Un resto ammesso dopo un elemento stampato: fine, spazio o parentesi chiusa. -/
def Follow (r : List Char) : Prop := r = [] ∨ (∃ r', r = ' ' :: r') ∨ (∃ r', r = ')' :: r')

theorem sym_follow (s : String) (r : List Char) (hs : symOk s = true) (hr : Follow r) :
    lexAux [] (s.toList ++ r) = .sym s :: lexAux [] r := by
  simp only [symOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hs
  rw [run [] _ r hs.2]
  simp only [List.nil_append]
  have hne : s.data ≠ [] := by have := hs.1; intro e; simp [String.toList, e] at this
  rcases hr with rfl | ⟨r', rfl⟩ | ⟨r', rfl⟩
  · simp [lexAux, flush, hne]
  · simp [lexAux, flush, hne, Char.isWhitespace]
  · simp [lexAux, flush, hne]

mutual
theorem lex_printC : ∀ (t : Sx) (r : List Char), wf symOk t = true → Follow r →
    lexAux [] (printC t ++ r) = toks t ++ lexAux [] r
  | .atom s, r, h, hr => by
    simp only [wf] at h
    simpa [printC, toks] using sym_follow s r h hr
  | .list xs, r, h, _ => by
    have hx : itemsWf symOk xs = true := by
      match xs, h with
      | .cons (.atom s) t, h => simp only [wf, Bool.and_eq_true] at h; simp [itemsWf, wf, h.1, h.2]
    have := lex_joinSp xs (')' :: r) hx (.inr (.inr ⟨r, rfl⟩))
    simp only [printC, toks, List.cons_append, List.append_assoc, List.singleton_append]
    simp only [lexAux, if_true, flush, if_true, this]
    simp only [List.nil_append]
    rw [this]; simp [lexAux, flush]
theorem lex_joinSp : ∀ (xs : Items) (r : List Char), itemsWf symOk xs = true → Follow r →
    lexAux [] (joinSp xs ++ r) = itemToks xs ++ lexAux [] r
  | .nil, r, _, _ => by simp [joinSp, itemToks]
  | .cons h .nil, r, hw, hr => by
    simp only [itemsWf, Bool.and_eq_true] at hw
    simp [joinSp, itemToks, lex_printC h r hw.1 hr]
  | .cons h (.cons h' t), r, hw, hr => by
    simp only [itemsWf, Bool.and_eq_true] at hw
    have e1 := lex_printC h (' ' :: (joinSp (.cons h' t) ++ r)) hw.1 (.inr (.inl ⟨_, rfl⟩))
    have e2 := lex_joinSp (.cons h' t) r (by simp [itemsWf, hw.2.1, hw.2.2]) hr
    simp only [joinSp, List.append_assoc, List.cons_append] at e1 ⊢
    rw [e1]
    simp only [lexAux, Char.isWhitespace]
    simp [flush, e2, itemToks]
end

theorem lex_print (t : Sx) (h : wf symOk t = true) : lex (printC t) = toks t := by
  simpa [lex, lexAux, flush] using lex_printC t [] h (.inl rfl)

/-- Il parser ricostruisce l'albero dal testo stampato. -/
theorem parse_print (t : Sx) (h : wf symOk t = true) :
    term symOk (size t) (lex (printC t)) = some (t, []) := by
  rw [lex_print t h]; exact parse_toks symOk t h

/-- Testo stampato uguale, albero uguale. -/
theorem print_injective (t u : Sx) (ht : wf symOk t = true) (hu : wf symOk u = true)
    (h : printC t = printC u) : t = u :=
  toks_injective symOk t u ht hu (by rw [← lex_print t ht, ← lex_print u hu, h])

#print axioms print_injective

end MDA.Lex
