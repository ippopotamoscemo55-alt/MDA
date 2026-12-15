import PipelineGen
import ExtractedScan

/- A conditional composition theorem, not an extraction of engine.run.
   No theorem about acorn, external witness serialization or JS runtime. -/
namespace MDA.Campaign
open MDA.Js MDA.Core MDA.Tables MDA.DecideLink MDA.Signature MDA.ExtractedScan
open MDA.Validate MDA.GenLink MDA.ValidateLink MDA.Pipeline

abbrev Generators := List (String × Val)

/-- Actual extracted stages, with independent interpreter states and recursion fuel.
The grammar is a parameter. The predicate does not assert that a raw grammar parses. -/
def Accepted (gl : Generators) (src : String) (c : Val) : Prop :=
  ∃ (f1 f2 f3 : Nat) (s s' u u' v v' : St) (t r : Val),
    ParseJs.parse f1 (.str src) s = .ok (t,s') ∧
    ValidateJs.validate f2 t (.map gl) u = .ok (r,u') ∧
    ConcreteJs.concrete f3 r (.map gl) v = .ok (c,v')

def Meaning (c : Val) (p : Formula) : Prop :=
  Validate.formula (toTree c) = some p ∧ encF p = c ∧ p.ok (fun _ => none) = true

theorem resolve {gl : Generators} {src : String} {c : Val} (hg : GensOk gl)
    (accepted : Accepted gl src c) : ∃ p, Meaning c p := by
  obtain ⟨f1,f2,f3,s,s',u,u',v,v',t,r,hpa,hv,hc⟩ := accepted
  have ht := ParseLink.parse_tv f1 src s t s' hpa
  obtain ⟨hck,hr⟩ := validate_gen gl hg t f2 u r u' ht hv
  rw [hr] at hc
  have he := concrete_run gl f3 t c v v' (.inl ht) hc
  rw [← he] at hck
  obtain ⟨p,hp,hok⟩ := Validate.validate_ok hck
  exact ⟨p,hp,formula_enc c (check_tv c _ _ hck) p hp,hok⟩

theorem unique {c : Val} {p q : Formula} (a : Meaning c p) (b : Meaning c q) : p = q :=
  Option.some.inj (a.1.symm.trans b.1)

/-- The same finite sample is used on both sides. The theorem supplies
both formulas before budgets, renderer or comparison output are chosen. -/
theorem textVerdict {gl : Generators} {x y : String} {c d : Val}
    (hg : GensOk gl) (left : Accepted gl x c) (right : Accepted gl y d) :
    ∃ p q, Meaning c p ∧ Meaning d q ∧
      ∀ (ts : List Tables) (good : Good ts) (fp fq a b : Nat),
      Formula.height p < fp → Formula.height q < fq →
      ∃ (l r : List Char), run c fp ts a = .ok l ∧ run d fq ts b = .ok r ∧
        ∀ (w : Val → M Val) (pool : Val) (steps : Nat) (s s' : St) (v : Val),
        CompareJs.check w pool steps (.str (String.mk l)) (.str (String.mk r)) s = .ok (v,s') →
        Outcome p (models ts) q (String.mk l) (String.mk r) (valid good) v := by
  obtain ⟨p,hp⟩ := resolve hg left
  obtain ⟨q,hq⟩ := resolve hg right
  refine ⟨p,q,hp,hq,?_⟩
  intro ts good fp fq a b hfp hfq
  obtain ⟨l,hl,_⟩ := certifiedRun hp.2.2 hfp good a
  obtain ⟨r,hr,_⟩ := certifiedRun hq.2.2 hfq good b
  refine ⟨l,r,by rw [← hp.2.1]; exact hl,by rw [← hq.2.1]; exact hr,?_⟩
  intro w pool steps s s' v checked
  exact compareRuns good hp.2.2 hq.2.2 hfp hfq hl hr w pool steps checked

#print axioms resolve
#print axioms unique
#print axioms textVerdict
end MDA.Campaign
