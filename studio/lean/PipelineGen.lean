import Pipeline
import GenQuant
/-!
Catena dal testo al valore di verità con generatori: `parse`, `validate` con la mappa `gens`,
`concrete` e `decide`, tutti estratti da engine.js. L'ipotesi `GensOk` (nessun generatore di nome
`all` o `ex`) è garantita da `grammar`; il controesempio senza di essa è in gens_conformance.js.
-/
namespace MDA.PipelineGen
open MDA.Js MDA.Core MDA.Validate MDA.ValidateLink MDA.DecideLink MDA.Tables MDA.GenLink MDA.Pipeline

section
variable (T : Tables) (hs : T.sound = true) (hp : shape T = true)

include hs hp in
/-- Dal testo al valore di verità attraverso i generatori: l'albero validato con `gens` resta invariato,
`concrete` restituisce `concreteV`, il risultato codifica una formula chiusa ben formata e
`decide` ne calcola il valore di verità. -/
theorem text_decide_gen (gl : List (String × Val)) (hg : GensOk gl)
    (f1 f2 f3 : Nat) (x : String) (st st' st2 st2' st3 st3' : St) (t r c : Val)
    (hpa : ParseJs.parse f1 (.str x) st = .ok (t, st'))
    (hv : ValidateJs.validate f2 t (.map gl) st2 = .ok (r, st2'))
    (hc : ConcreteJs.concrete f3 t (.map gl) st3 = .ok (c, st3')) :
    r = t ∧ c = concreteV gl t ∧ ∃ f : Formula, formula (toTree c) = some f ∧ encF f = c ∧
      f.ok (fun _ => none) = true ∧
      ∀ fuel, Formula.height f < fuel → ∀ (k : Nat) (s0 : St) (v : Val) (s1 : St),
        DecideJs.decide fuel c (encS T) ⟨s0.env, k⟩ = .ok (v, s1) →
        v = .bool (f.run T.space (fun _ => 0)) := by
  have ht := ParseLink.parse_tv f1 x st t st' hpa
  obtain ⟨hck, hr⟩ := validate_gen gl hg t f2 st2 r st2' ht hv
  have hce := concrete_run gl f3 t c st3 st3' (.inl ht) hc
  rw [← hce] at hck
  obtain ⟨f, hf, hok⟩ := validate_ok hck
  have he := formula_enc c (check_tv c _ _ hck) f hf
  refine ⟨hr, hce, f, hf, he, hok, fun fuel hfuel k s0 v s1 h => ?_⟩
  rw [← he] at h
  exact decide_correct T hs hp f hok k fuel hfuel s0 v s1 h
end

/-- Caso senza generatori: su un albero accettato da `validate` senza mappa, `concrete` con la
mappa vuota è l'identità; la catena di `text_decide` resta quella di Pipeline. -/
theorem concrete_empty (f1 f2 f3 : Nat) (x : String) (st st' st2 st2' st3 st3' : St) (t r c : Val)
    (hpa : ParseJs.parse f1 (.str x) st = .ok (t, st'))
    (hv : ValidateJs.validate f2 t .undef st2 = .ok (r, st2'))
    (hc : ConcreteJs.concrete f3 t (.map []) st3 = .ok (c, st3')) : c = t := by
  have ht := ParseLink.parse_tv f1 x st t st' hpa
  obtain ⟨hck, -, -⟩ := ParseLink.parse_validate f1 f2 x st st' st2 st2' t r hpa hv
  rw [concrete_run [] f3 t c st3 st3' (.inl ht) hc]
  exact concreteV_nil t _ _ hck

#print axioms text_decide_gen
#print axioms concrete_empty

end MDA.PipelineGen
