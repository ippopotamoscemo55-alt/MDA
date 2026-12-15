import Transfer

namespace MDA.Sample
open MDA.Core

def passes (p q : Formula) (m : Core.Space) : Bool :=
  m.valid && (!(p.run m (fun _ => 0)) || q.run m (fun _ => 0))

def OnList (p q : Formula) (ms : List Core.Space) : Prop :=
  ∀ m ∈ ms, ∃ h : m.valid = true,
    General.satisfies (Transfer.space m h) p → General.satisfies (Transfer.space m h) q

theorem correct (p q : Formula) (ms : List Core.Space)
    (hp : p.ok (fun _ => none) = true) (hq : q.ok (fun _ => none) = true)
    (h : ms.all (passes p q) = true) : OnList p q ms := by
  intro m hm
  have hc := List.all_eq_true.mp h m hm
  simp only [passes, Bool.and_eq_true] at hc
  obtain ⟨hv, hi⟩ := hc
  refine ⟨hv, fun hx => (Transfer.transfer hv q hq).mp ?_⟩
  have ht := (Transfer.transfer hv p hp).mpr hx
  simpa [ht] using hi

#print axioms correct
end MDA.Sample
