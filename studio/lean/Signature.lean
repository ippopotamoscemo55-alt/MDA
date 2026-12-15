import Budget
import CompareLink

/- Shared budget across an ordered list of finite spaces.
   The recursive specification is independent of the JavaScript producer.
   The consumer below is the extracted CompareJs.check. -/
namespace MDA.Signature
open MDA.Core MDA.Budget MDA.CompareLink

def truth (p : Formula) (ms : List Core.Space) (i : Nat) : Bool :=
  (ms[i]?.map fun m => p.run m (fun _ => 0)).getD false

def bit (b : Bool) : Char := if b then '1' else '0'

def scan (p : Formula) : List Core.Space → Nat → List Char
  | [], _ => []
  | m :: ms, fuel =>
    match execute (compile m (fun _ => 0) p) fuel with
    | none => List.replicate (ms.length + 1) '?'
    | some (b,left) => bit b :: scan p ms left

def signature (p : Formula) (ms : List Core.Space) (fuel : Nat) : String :=
  String.mk (scan p ms fuel)

variable (p : Formula) (ms : List Core.Space) (fuel : Nat)

theorem scan_spec :
    (scan p ms fuel).length = ms.length ∧
    (∀ c ∈ scan p ms fuel, c = '0' ∨ c = '1' ∨ c = '?') ∧
    ∀ i c, (scan p ms fuel)[i]? = some c → c = '?' ∨ c = bit (truth p ms i) := by
  induction ms generalizing fuel with
  | nil => simp [scan]
  | cons m ms ih =>
    rw [scan, exact_cost]
    by_cases hcost : cost (compile m (fun _ => 0) p) ≤ fuel
    · rw [if_pos hcost]
      simp only [compile_correct]
      obtain ⟨hl,ha,hi⟩ := ih (fuel - cost (compile m (fun _ => 0) p))
      refine ⟨by simp [hl], ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · unfold bit; split <;> simp
        · exact ha c hc
      · intro i c h
        cases i with
        | zero => simp [truth] at h ⊢; exact Or.inr h.symm
        | succ i => exact hi i c h
    · rw [if_neg hcost]
      refine ⟨by simp, ?_, ?_⟩
      · intro c hc
        exact Or.inr (Or.inr (List.mem_replicate.mp hc).2)
      · intro i c hc
        exact Or.inl (List.mem_replicate.mp (List.mem_of_getElem? hc)).2

theorem length : (signature p ms fuel).length = ms.length := (scan_spec p ms fuel).1
theorem bits : Bits (signature p ms fuel) := (scan_spec p ms fuel).2.1
theorem sound : SigOk (truth p ms) (signature p ms fuel) := by
  intro i
  constructor <;> intro h <;>
    have hbit := (scan_spec p ms fuel).2.2 i _ h <;>
    cases e : truth p ms i <;> simp [e,bit] at hbit ⊢

private theorem charBound (l : List Char) (h : ∀ c ∈ l, c = '0' ∨ c = '1' ∨ c = '?')
    (i j : String.Pos) : (String.utf8GetAux l i j).toNat ≤ 65535 := by
  induction l generalizing i with
  | nil => exact (by decide : (default : Char).toNat ≤ 65535)
  | cons c cs ih =>
    rw [String.utf8GetAux]
    split
    · rcases h c (by simp) with rfl | rfl | rfl <;> decide
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

private theorem ascii (s : String) (h : Bits s) (i : String.Pos) :
    String.anyAux s s.endPos (·.toNat > 0xFFFF) i = false := by
  rw [String.anyAux]
  split
  · rename_i hi
    have hc : (s.get i).toNat ≤ 65535 := charBound s.data h 0 i
    simp only [Nat.not_lt.mpr hc, decide_false, Bool.false_eq_true, if_false]
    exact ascii s h (s.next i)
  · rfl
termination_by s.endPos.1 - i.1
decreasing_by exact Nat.sub_lt_sub_left (by assumption) (String.lt_next s i)

theorem bmp : Bmp (signature p ms fuel) := ascii _ (bits p ms fuel) 0

/-- Each resolved bit survives every budget increase, including a budget
that was exhausted strictly later in the list. -/
theorem stable (more : Nat) (le : fuel ≤ more) (i : Nat) (c : Char)
    (hc : c ≠ '?') (h : (scan p ms fuel)[i]? = some c) :
    (scan p ms more)[i]? = some c := by
  induction ms generalizing fuel more i with
  | nil => simp [scan] at h
  | cons m ms ih =>
    rw [scan, exact_cost] at h ⊢
    by_cases ok : cost (compile m (fun _ => 0) p) ≤ fuel
    · rw [if_pos ok] at h
      rw [if_pos (Nat.le_trans ok le)]
      cases i with
      | zero => exact h
      | succ i => exact ih _ _ (Nat.sub_le_sub_right le _) i h
    · rw [if_neg ok] at h
      exact (hc (List.mem_replicate.mp (List.mem_of_getElem? h)).2).elim

open MDA.Js MDA.CompareJs
def required (p : Formula) (ms : List Core.Space) : Nat :=
  (ms.map (fun m => cost (compile m (fun _ => 0) p))).sum

/-- An exact threshold, with no restriction on the size or order of the list. -/
theorem complete : '?' ∉ (signature p ms fuel).data ↔ required p ms ≤ fuel := by
  change '?' ∉ scan p ms fuel ↔ _
  induction ms generalizing fuel with
  | nil => simp [scan,required]
  | cons m ms ih =>
    rw [scan,exact_cost]
    have eq : required p (m :: ms) = cost (compile m (fun _ => 0) p) + required p ms := by
      simp [required]
    rw [eq]
    by_cases h : cost (compile m (fun _ => 0) p) ≤ fuel
    · rw [if_pos h]
      have ne : ∀ b, '?' ≠ bit b := by intro b; cases b <;> decide
      simp only [List.mem_cons, ne, false_or, ih]
      omega
    · rw [if_neg h]
      have hx : '?' ∈ List.replicate (ms.length+1) '?' :=
        List.mem_replicate.mpr ⟨by omega,rfl⟩
      simp only [hx, not_true_eq_false, false_iff]
      omega

theorem stableRef (q : Formula) {a b a' b' i : Nat} (ha : a ≤ a') (hb : b ≤ b')
    (h : Ref (signature p ms a) (signature q ms b) i) :
    Ref (signature p ms a') (signature q ms b') i :=
  ⟨stable p ms a a' ha i '1' (by decide) h.1,stable q ms b b' hb i '0' (by decide) h.2⟩

#print axioms complete
#print axioms stableRef

structure Certified (p : Formula) (ms : List Core.Space) (s : String) : Prop where
  len : s.length = ms.length
  bits : Bits s
  sound : SigOk (truth p ms) s

theorem certified : Certified p ms (signature p ms fuel) :=
  ⟨length p ms fuel,bits p ms fuel,sound p ms fuel⟩

def Outcome (q : Formula) (left right : String)
    (valid : ∀ m ∈ ms, m.valid = true)
    (r : Val) : Prop :=
    (∃ (i : Nat) (hi : i < ms.length) (v : Val),
      r = .obj [("status",.str "refuted"),("witness",v)] ∧
      General.satisfies (Transfer.space ms[i] (valid _ (List.getElem_mem hi))) p ∧
      ¬ General.satisfies (Transfer.space ms[i] (valid _ (List.getElem_mem hi))) q) ∨
    (r = .obj [("status",.str "unknown")] ∧
      ∃ i < ms.length, Unk left right i) ∨
    (r = .obj [("status",.str "bounded")] ∧
      ∀ (i : Nat) (hi : i < ms.length),
        General.satisfies (Transfer.space ms[i] (valid _ (List.getElem_mem hi))) p →
        General.satisfies (Transfer.space ms[i] (valid _ (List.getElem_mem hi))) q)

/-- Semantic content of completed executions of the extracted comparator.
The external witness renderer is arbitrary, so we certify the model index
and make no assertion about the bytes produced by that renderer. -/
theorem compareCertified (q : Formula) {left right : String}
    (l : Certified p ms left) (rgt : Certified q ms right)
    (valid : ∀ m ∈ ms, m.valid = true)
    (hp : p.ok (fun _ => none) = true) (hq : q.ok (fun _ => none) = true)
    (w : Val → M Val) (pool : Val) (steps : Nat) {st st' : St} {r : Val}
    (ran : check w pool steps (.str left) (.str right) st =
      .ok (r,st')) :
    Outcome p ms q left right valid r := by
  rcases check_spec w pool steps (ascii _ l.bits 0) (ascii _ rgt.bits 0) ran with
    ⟨i,hi,ref,_,_,v,_,_,_,_,_,hr⟩ | ⟨_,⟨i,hi,u⟩,hr⟩ | ⟨hb,hr⟩
  · have him : i < ms.length := by simpa [l.len,rgt.len] using hi
    have hm := valid ms[i] (List.getElem_mem him)
    obtain ⟨yes,no⟩ := refuted_sound l.sound rgt.sound ref
    simp [truth, him] at yes no
    refine .inl ⟨i,him,v,hr,(Transfer.transfer hm p hp).mp yes,?_⟩
    intro h
    have ht := (Transfer.transfer hm q hq).mpr h
    simp [no] at ht
  · exact .inr (.inl ⟨hr,i,by simpa [l.len,rgt.len] using hi,u⟩)
  · refine .inr (.inr ⟨hr,?_⟩)
    intro i hi h
    have hm := valid ms[i] (List.getElem_mem hi)
    have yes := (Transfer.transfer hm p hp).mpr h
    have result := bounded_sound l.sound rgt.sound
      l.bits rgt.bits (by simp [l.len,rgt.len]) hb i (by simpa [l.len,rgt.len] using hi)
    apply (Transfer.transfer hm q hq).mp
    simpa [truth,hi] using result (by simpa [truth,hi] using yes)

#print axioms sound
theorem verdict (q : Formula) (other : Nat)
    (valid : ∀ m ∈ ms, m.valid = true)
    (hp : p.ok (fun _ => none) = true) (hq : q.ok (fun _ => none) = true)
    (w : Val → M Val) (pool : Val) (steps : Nat) {st st' : St} {r : Val}
    (ran : check w pool steps (.str (signature p ms fuel)) (.str (signature q ms other)) st =
      .ok (r,st')) :
    Outcome p ms q (signature p ms fuel) (signature q ms other) valid r :=
  compareCertified p ms q (certified p ms fuel) (certified q ms other) valid hp hq w pool steps ran

/-- A countermodel in any ordered sample refutes an unrestricted implication.
No enumeration or coverage assumption on finite topologies is needed. -/
theorem refutes (q : Formula) (other : Nat)
    (valid : ∀ m ∈ ms, m.valid = true)
    (hp : p.ok (fun _ => none) = true) (hq : q.ok (fun _ => none) = true)
    (w : Val → M Val) (pool : Val) (steps : Nat) {st st' : St} {v : Val}
    (ran : check w pool steps (.str (signature p ms fuel)) (.str (signature q ms other)) st =
      .ok (.obj [("status",.str "refuted"),("witness",v)],st')) :
    ¬ (∀ (X : Type) (s : MDA.Space X), General.satisfies s p → General.satisfies s q) := by
  intro universal
  rcases verdict p ms fuel q other valid hp hq w pool steps ran with
    ⟨i,hi,_,_,yes,no⟩ | ⟨impossible,_⟩ | ⟨impossible,_⟩
  · exact no (universal _ _ yes)
  · simp at impossible
  · simp at impossible

/-- A bounded answer survives additional visits. At each position it is
enough that the premise stays false or the conclusion stays true. -/
theorem stableBounded (q : Formula) {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b')
    (h : ∀ i < ms.length, ¬ Ref (signature p ms a) (signature q ms b) i ∧
                           ¬ Unk (signature p ms a) (signature q ms b) i) :
    ∀ i < ms.length, ¬ Ref (signature p ms a') (signature q ms b') i ∧
                      ¬ Unk (signature p ms a') (signature q ms b') i := by
  intro i hi
  obtain ⟨x,hx,mx⟩ := ch_mem (a := signature p ms a) (i := i) (by simpa [length] using hi)
  obtain ⟨y,hy,my⟩ := ch_mem (a := signature q ms b) (i := i) (by simpa [length] using hi)
  have old := h i hi
  have decisive : ch (signature p ms a) i = some '0' ∨ ch (signature q ms b) i = some '1' := by
    rcases bits p ms a x mx with rfl|rfl|rfl <;>
      rcases bits q ms b y my with rfl|rfl|rfl <;> simp_all [Ref,Unk]
  rcases decisive with left|right
  · have hl : ch (signature p ms a') i = some '0' := stable p ms a a' ha i _ (by decide) left
    simp [Ref,Unk,hl]
  · have hr : ch (signature q ms b') i = some '1' := stable q ms b b' hb i _ (by decide) right
    simp [Ref,Unk,hr]

#print axioms refutes
#print axioms stableBounded
#print axioms stable
#print axioms verdict
end MDA.Signature
