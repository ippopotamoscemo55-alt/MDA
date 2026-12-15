import Signature
import DecideLink

/- The loop is written in Lean. Each evaluation uses the extracted decide,
including its real remaining visit counter. A recursion error is never LIMIT. -/
namespace MDA.ExtractedScan
open MDA.Core MDA.Js MDA.Tables MDA.DecideLink MDA.Signature MDA.CompareLink

def Good (ts : List Tables) : Prop :=
  ∀ t ∈ ts, t.sound = true ∧ shape t = true ∧ t.space.valid = true

def models (ts : List Tables) := ts.map Tables.space

theorem valid {ts : List Tables} (h : Good ts) : ∀ m ∈ models ts, m.valid = true := by
  intro m hm
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  exact (h t ht).2.2

def call (c : Val) (fuel : Nat) (t : Tables) (k : Nat) :=
  DecideJs.decide fuel c (encS t) ⟨fun _ => none,k⟩

def run (c : Val) (fuel : Nat) : List Tables → Nat → Except Exc (List Char)
  | [], _ => .ok []
  | t :: ts, k =>
    match call c fuel t k with
    | .error .limit => .ok (List.replicate (ts.length+1) '?')
    | .error e => .error e
    | .ok (.bool b, s) =>
      if s.left < 0 then .error .unsupported
      else (run c fuel ts s.left.toNat).map (fun xs => bit b :: xs)
    | .ok _ => .error .unsupported

theorem one {p : Formula} {fuel : Nat} (ok : p.ok (fun _ => none) = true)
    (hf : Formula.height p < fuel) {t : Tables} (hs : t.sound = true)
    (hp : shape t = true) (k : Nat) :
    call (encF p) fuel t k = .error .limit ∨
    ∃ s : St, call (encF p) fuel t k = .ok (.bool (p.run t.space (fun _ => 0)),s) ∧ 0 ≤ s.left := by
  have ha := decide_agrees t hs hp p ok k fuel hf (fun _ => none)
  unfold call
  cases h : DecideJs.decide fuel (encF p) (encS t) ⟨fun _ => none,k⟩ with
  | error e =>
    have he := decide_limit t hs hp p ok k fuel hf _ e h
    exact .inl (by rw [he])
  | ok pair =>
    obtain ⟨v,s⟩ := pair
    have hv := decide_correct t hs hp p ok k fuel hf ⟨fun _ => none,k⟩ v s h
    rw [h] at ha
    right
    refine ⟨s,by rw [hv],?_⟩
    cases he : Visits.execTB t p (fun _ => 0) k with
    | none => rw [he] at ha; contradiction
    | some res =>
      obtain ⟨b,e,j⟩ := res
      rw [he] at ha
      simp only [Agrees] at ha
      rw [ha.2.1]
      exact Int.ofNat_nonneg _

theorem certifiedRun {p : Formula} {fuel : Nat} (ok : p.ok (fun _ => none) = true)
    (hf : Formula.height p < fuel) {ts : List Tables} (good : Good ts) (k : Nat) :
    ∃ cs, run (encF p) fuel ts k = .ok cs ∧ Certified p (models ts) (String.mk cs) := by
  induction ts generalizing k with
  | nil => exact ⟨[],rfl,⟨rfl,by simp [Bits],by simp [SigOk,ch]⟩⟩
  | cons t ts ih =>
    obtain ⟨hs,hp,_⟩ := good t (by simp)
    rw [run]
    rcases one ok hf hs hp k with h | ⟨s,h,hn⟩
    · rw [h]
      refine ⟨_,rfl,⟨by simp [models,String.length],?_,?_⟩⟩
      · intro c hc
        exact .inr (.inr (List.mem_replicate.mp hc).2)
      · intro i
        constructor <;> intro hc <;>
          have bad := (List.mem_replicate.mp (List.mem_of_getElem? hc)).2 <;> contradiction
    · obtain ⟨xs,he,hl,ha,hi⟩ := ih (fun u hu => good u (List.mem_cons_of_mem _ hu)) s.left.toNat
      rw [h]
      simp only [Int.not_lt.mpr hn, if_false, he, Except.map]
      refine ⟨_,rfl,⟨?_,?_,?_⟩⟩
      · change xs.length + 1 = (models ts).length + 1
        exact congrArg Nat.succ hl
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · unfold bit; split <;> simp
        · exact ha _ hc
      · intro i
        cases i with
        | zero =>
          simp [ch,truth,models,bit]
        | succ i => exact hi i

/-- A comparison of two successful scans of the same ordered tables has a
semantic verdict for the two closed formulas, even for different budgets. -/
theorem compareRuns {p q : Formula} {ts : List Tables} (good : Good ts)
    (hp : p.ok (fun _ => none) = true) (hq : q.ok (fun _ => none) = true)
    {fp fq a b : Nat} (hfp : Formula.height p < fp) (hfq : Formula.height q < fq)
    {l r : List Char} (hl : run (encF p) fp ts a = .ok l) (hr : run (encF q) fq ts b = .ok r)
    (w : Val → M Val) (pool : Val) (steps : Nat) {st st' : St} {v : Val}
    (checked : CompareJs.check w pool steps (.str (String.mk l)) (.str (String.mk r)) st = .ok (v,st')) :
    Outcome p (models ts) q (String.mk l) (String.mk r) (valid good) v := by
  obtain ⟨xs,hx,cx⟩ := certifiedRun hp hfp good a
  obtain ⟨ys,hy,cy⟩ := certifiedRun hq hfq good b
  rw [hl] at hx
  rw [hr] at hy
  cases hx
  cases hy
  exact compareCertified _ _ _ cx cy (valid good) hp hq w pool steps checked

#print axioms one
#print axioms certifiedRun
#print axioms compareRuns
end MDA.ExtractedScan
