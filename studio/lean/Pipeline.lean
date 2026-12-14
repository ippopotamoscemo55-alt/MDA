import ParseLink
import DecideLink
/-!
Catena completa sul testo: `parse` estratto, `validate` estratto e `decide` estratto.
Se il testo è accettato e validato, l'albero prodotto è la codifica di una formula ben formata
e ogni valore restituito da `decide` su quell'albero è il valore di verità della formula.
-/
namespace MDA.Pipeline
open MDA.Js MDA.Core MDA.Validate MDA.ValidateLink MDA.DecideLink MDA.Tables

def n1 : Op1 → String
  | .not => "not" | .opened => "open" | .closed => "closed" | .cl => "cl" | .int => "int" | .neg => "neg"
  | .sing => "sing" | .union => "@union"
def n2 : Op2 → String
  | .and => "and" | .or => "or" | .imp => "imp" | .iff => "iff" | .mem => "in" | .eq => "eq"
  | .member => "@member" | .sub => "sub" | .disj => "disj" | .same => "same" | .meet => "meet" | .join => "join"
theorem op1_inv {op : String} {o : Op1} (h : op1 op = some o) : op = n1 o := by
  revert h; unfold op1; split <;> intro h <;> first | (cases h; rfl) | cases h
theorem op2_inv {op : String} {o : Op2} (h : op2 op = some o) : op = n2 o := by
  revert h; unfold op2; split <;> intro h <;> first | (cases h; rfl) | cases h
theorem dom_inv {k : String} {d : Dom} (h : dom k = some d) : k = d.text := by
  revert h; unfold dom; split <;> intro h <;> first | (cases h; rfl) | cases h

theorem toTree_leaf {t : Val} (ht : TV t) {x : String} (h : toTree t = .leaf x) : t = .str x := by
  cases ht with
  | leaf y => simp only [toTree, Tree.leaf.injEq] at h; rw [h]
  | node op args _ => rcases args with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩ <;> simp [toTree] at h

theorem term_enc : ∀ t, TV t → ∀ u, term (toTree t) = some u → encT u = t := by
  intro t ht
  induction ht with
  | leaf x => intro u h; simp only [toTree, term, Option.some.injEq] at h; subst h; rfl
  | node op args hargs ih =>
    intro u h
    rcases args with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩ <;> simp only [toTree, term, reduceCtorEq] at h
    · unfold term at h
      split at h <;> first
        | (simp only [Option.some.injEq] at h; subst h
           have e1 := op1_inv ‹op1 op = _›; have e2 := toTree_leaf (hargs a (by simp)) ‹toTree a = _›
           subst e1; subst e2; rfl)
        | (obtain ⟨u', hu', rfl⟩ := Option.map_eq_some'.mp h; have e1 := op1_inv ‹op1 op = _›; subst e1
           rw [encT, ih a (by simp) u' hu']; rfl)
        | (cases h)
    · skip
      split at h <;> first
        | (cases h1 : term (toTree a) <;> cases h2 : term (toTree b) <;> simp [h1, h2] at h
           rename_i u1 u2; subst h
           have e1 := op2_inv ‹op2 op = _›; subst e1
           rw [encT, ih a (by simp) u1 h1, ih b (by simp) u2 h2]; rfl)
        | (cases h)

theorem formula_enc : ∀ t, TV t → ∀ f, formula (toTree t) = some f → encF f = t := by
  intro t ht
  induction ht with
  | leaf x => intro f h; simp [toTree, formula] at h
  | node op args hargs ih =>
    intro f h
    have tv : ∀ v ∈ args, ∀ u, term (toTree v) = some u → encT u = v := fun v hv => term_enc v (hargs v hv)
    rcases args with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩ <;> simp only [toTree, formula, reduceCtorEq] at h
    · split at h <;> first
        | (obtain ⟨u', hu', rfl⟩ := Option.map_eq_some'.mp h; have e1 := op1_inv ‹op1 op = _›; subst e1
           first | (rw [encF, ih a (by simp) u' hu']; rfl) | (simp only [encF, encA, Function.comp]; rw [tv a (by simp) u' hu']; rfl))
        | (cases h)
    · rw [formula.eq_def] at h; simp only at h
      split at h <;> first
        | (cases h1 : formula (toTree a) <;> cases h2 : formula (toTree b) <;> simp [h1, h2] at h
           rename_i u1 u2; subst h; have e1 := op2_inv ‹op2 op = _›; subst e1
           rw [encF, ih a (by simp) u1 h1, ih b (by simp) u2 h2]; rfl)
        | (cases h1 : term (toTree a) <;> cases h2 : term (toTree b) <;> simp [h1, h2] at h
           rename_i u1 u2; subst h; have e1 := op2_inv ‹op2 op = _›; subst e1
           simp only [encF, encA]; rw [tv a (by simp) u1 h1, tv b (by simp) u2 h2]; rfl)
        | (obtain ⟨u', hu', rfl⟩ := Option.map_eq_some'.mp h; have e1 := op2_inv ‹op2 op = _›; subst e1
           first
             | (have e2 := toTree_leaf (hargs a (by simp)) ‹toTree a = _›; subst e2
                simp only [encF, encA]; rw [tv b (by simp) u' hu']; rfl)
             | (have e2 := toTree_leaf (hargs b (by simp)) ‹toTree b = _›; subst e2
                simp only [encF, encA]; rw [tv a (by simp) u' hu']; rfl))
        | (simp only [Option.some.injEq] at h; subst h; have e1 := op2_inv ‹op2 op = _›; subst e1
           have e2 := toTree_leaf (hargs a (by simp)) ‹toTree a = _›
           have e3 := toTree_leaf (hargs b (by simp)) ‹toTree b = _›
           subst e2; subst e3; rfl)
        | (cases h)
    · have ha := hargs a (by simp); have hb := hargs b (by simp)
      cases ha with
      | node o1 l1 _ => rcases l1 with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩ <;> simp [toTree, formula] at h
      | leaf x =>
      cases hb with
      | node o1 l1 _ => rcases l1 with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩ <;> simp [toTree, formula] at h
      | leaf k =>
        simp only [toTree, formula] at h
        split at h
        · subst_vars
          cases h1 : dom k <;> cases h2 : formula (toTree c) <;> simp [h1, h2] at h
          subst h; rw [encF, ih c (by simp) _ h2, ← dom_inv h1]
        · split at h
          · subst_vars
            cases h1 : dom k <;> cases h2 : formula (toTree c) <;> simp [h1, h2] at h
            subst h; rw [encF, ih c (by simp) _ h2, ← dom_inv h1]
          · cases h

section
variable (T : Tables) (hs : T.sound = true) (hp : shape T = true)

include hs hp in
/-- Dal testo al valore di verità: `parse`, poi `validate`, poi `decide`, tutti estratti da engine.js. -/
theorem text_decide (f1 f2 : Nat) (x : String) (st st' st2 st2' : St) (t r : Val)
    (hpa : ParseJs.parse f1 (.str x) st = .ok (t, st'))
    (hv : ValidateJs.validate f2 t .undef st2 = .ok (r, st2')) :
    r = t ∧ ∃ f : Formula, formula (toTree t) = some f ∧ encF f = t ∧
      ∀ fuel, Formula.height f < fuel → ∀ (k : Nat) (s0 : St) (v : Val) (s1 : St),
        DecideJs.decide fuel t (encS T) ⟨s0.env, k⟩ = .ok (v, s1) →
        v = .bool (f.run T.space (fun _ => 0)) := by
  obtain ⟨_, hr, f, hf, hok⟩ := ParseLink.parse_validate f1 f2 x st st' st2 st2' t r hpa hv
  have ht := ParseLink.parse_tv f1 x st t st' hpa
  have he := formula_enc t ht f hf
  refine ⟨hr, f, hf, he, fun fuel hfuel k s0 v s1 h => ?_⟩
  rw [← he] at h
  exact decide_correct T hs hp f hok k fuel hfuel s0 v s1 h
end

#print axioms formula_enc
#print axioms text_decide

end MDA.Pipeline
