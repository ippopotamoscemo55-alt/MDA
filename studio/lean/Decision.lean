import Transfer

namespace MDA.Decision
open MDA.Core

-- The claim is data. In particular false is different from an absent result.
structure Claim where
  n : Nat
  opens : List Nat
  source : String
  value : Bool

def check (m : Core.Space) (f : Formula) (c : Claim) : Bool :=
  m.n == c.n && m.opens == c.opens && f.text == c.source &&
  m.valid && f.ok (fun _ => none) && f.run m (fun _ => 0) == c.value

def Exact (m : Core.Space) (f : Formula) (c : Claim) : Prop :=
  m.n = c.n ∧ m.opens = c.opens ∧ f.text = c.source ∧
  f.ok (fun _ => none) = true ∧ ∃ h : m.valid = true,
    (c.value = true ↔ General.satisfies (Transfer.space m h) f)

theorem correct (m : Core.Space) (f : Formula) (c : Claim) :
    check m f c = true ↔ Exact m f c := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, Exact]
  constructor
  · rintro ⟨⟨⟨⟨⟨n,o⟩,s⟩,h⟩,ok⟩,v⟩
    exact ⟨n,o,s,ok,h,by rw [← v]; exact Transfer.transfer h f ok⟩
  · rintro ⟨n,o,s,ok,h,r⟩
    refine ⟨⟨⟨⟨⟨n,o⟩,s⟩,h⟩,ok⟩,?_⟩
    have e := (Transfer.transfer h f ok).trans r.symm
    cases v : c.value <;> simp [v] at e ⊢ <;> exact e

theorem unique (m : Core.Space) (f : Formula) (a b : Claim)
    (ha : check m f a = true) (hb : check m f b = true) : a = b := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ha hb
  cases a
  cases b
  simp_all

def checkResult (m : Core.Space) (f : Formula) (input : Option Claim) :=
  input.any (check m f)

theorem accepted (m : Core.Space) (f : Formula) (input : Option Claim) :
    checkResult m f input = true ↔ ∃ c, input = some c ∧ Exact m f c := by
  cases input <;> simp [checkResult, correct]

#print axioms accepted
#print axioms correct
#print axioms unique
end MDA.Decision
