import ExtractedScan
namespace MDA.VisitStability
open MDA.Core MDA.Mutable MDA.Tables MDA.Visits

def Preserves (f : Env → Nat → Option (Bool × Env × Nat)) :=
  ∀ e k b e' j, f e k = some (b,e',j) →
    ∀ d, f e (k+d) = some (b,e',j+d)

theorem scan_more (a : Bool) (x : String) (f : Env → Nat → Option (Bool × Env × Nat))
    (hf : Preserves f) (vs : List Nat) : Preserves (scanB a x f vs) := by
  induction vs with
  | nil =>
    intro e k b e' j h d
    simp [scanB] at h ⊢
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp
  | cons v vs ih =>
    intro e k b e' j h d
    cases he : f (bind e x v) k with
    | none => simp [scanB,he] at h
    | some res =>
      obtain ⟨r,s,n⟩ := res
      simp only [scanB,he,hf _ _ _ _ _ he d] at h ⊢
      split at h
      · rename_i eq; rw [if_pos eq]; exact ih _ _ _ _ _ h d
      · rename_i ne; rw [if_neg ne]
        obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h) |>.imp_right Prod.mk.inj
        rfl

theorem exec_more (t : Tables) (p : Formula) : Preserves (execTB t p) := by
  induction p with
  | atom a =>
    intro e k b e' j h d
    by_cases hc : Budget.atomCost a ≤ k
    · have h' : Budget.atomCost a ≤ k+d := by omega
      simp [execTB,pay,hc,h'] at h ⊢
      exact ⟨h.1,h.2.1,by omega⟩
    · simp [execTB,pay,hc] at h
  | neg a ha =>
    intro e k b e' j h d
    cases k with
    | zero => simp [execTB,pay] at h
    | succ k =>
      rw [Nat.succ_add]
      simp only [execTB,pay, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
        if_true, Option.bind_some, Option.some_bind] at h ⊢
      cases he : execTB t a e k with
      | none => simp [he] at h
      | some res =>
        obtain ⟨r,s,n⟩ := res
        simp only [he,ha _ _ _ _ _ he d,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h ⊢
        simp at h; simp [h]
  | _ =>
    intro e k b e' j h d
    cases k with
    | zero => simp [execTB,pay] at h
    | succ k =>
      rw [Nat.succ_add]
      simp only [execTB,pay, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
        if_true, Option.bind_some, Option.some_bind] at h ⊢
      first
      | rename_i x domain a ha
        cases hd : t.dom domain with
        | none => simp [hd] at h
        | some vs =>
          simp only [hd,Option.some_bind] at h ⊢
          exact scan_more _ _ _ ha vs _ _ _ _ _ h d
      | rename_i a c ha hc
        cases he : execTB t a e k with
        | none => simp [he] at h
        | some res =>
          obtain ⟨r,s,n⟩ := res
          simp only [he,ha _ _ _ _ _ he d, Option.some_bind, Option.map_some] at h ⊢
          first
          | split at h <;> rename_i hh <;> simp only [hh,if_true,if_false] <;>
              first | exact hc _ _ _ _ _ h d | simp at h; simp [h]
          | cases hz : execTB t c s n with
            | none => simp [hz] at h
            | some out =>
              obtain ⟨u,v,w⟩ := out
              simp [hz] at h
              rw [hc _ _ _ _ _ hz d]
              simp [h]

open MDA.Js MDA.DecideLink MDA.ExtractedScan MDA.Signature

theorem call_more {t : Tables} {p : Formula} {fuel k : Nat} {b : Bool} {s : St}
    (hs : t.sound = true) (hp : shape t = true)
    (ok : p.ok (fun _ => none) = true) (hf : Formula.height p < fuel)
    (h : call (encF p) fuel t k = .ok (.bool b,s)) (d : Nat) :
    ∃ u, call (encF p) fuel t (k+d) = .ok (.bool b,u) ∧
      0 ≤ u.left ∧ u.left.toNat = s.left.toNat + d := by
  have a := decide_agrees t hs hp p ok k fuel hf (fun _ => none)
  have z := decide_agrees t hs hp p ok (k+d) fuel hf (fun _ => none)
  unfold call at *
  rw [h] at a
  cases he : execTB t p (fun _ => 0) k with
  | none => rw [he] at a; contradiction
  | some out =>
    obtain ⟨r,e,j⟩ := out
    rw [he] at a
    rw [exec_more t p _ _ _ _ _ he d] at z
    cases hz : DecideJs.decide fuel (encF p) (encS t) ⟨fun _ => none,(k+d : Nat)⟩ with
    | error err => rw [hz] at z; contradiction
    | ok pair =>
      obtain ⟨v,u⟩ := pair
      rw [hz] at z
      simp only [Agrees] at a z
      refine ⟨u,by rw [z.1, a.1], ?_, ?_⟩
      · rw [z.2.1]; omega
      · rw [z.2.1,a.2.1]; omega

/-- More visits preserve every earlier decision, including after short-circuiting. -/
theorem stableRun {ts : List Tables} {p : Formula} {fuel : Nat}
    (ok : p.ok (fun _ => none) = true) (hf : Formula.height p < fuel)
    (good : Good ts) (k d : Nat) :
    ∃ xs ys, run (encF p) fuel ts k = .ok xs ∧ run (encF p) fuel ts (k+d) = .ok ys ∧
      ∀ (i : Nat) c, xs[i]? = some c → c ≠ '?' → ys[i]? = some c := by
  induction ts generalizing k with
  | nil => exact ⟨[],[],rfl,rfl,by simp⟩
  | cons t ts ih =>
    obtain ⟨hs,hp,_⟩ := good t (by simp)
    rcases one ok hf hs hp k with h | ⟨s,h,hn⟩
    · obtain ⟨ys,hy,_⟩ := certifiedRun ok hf good (k+d)
      refine ⟨List.replicate (ts.length+1) '?',ys,?_,hy,?_⟩
      · rw [run,h]
      · intro i c hi ne
        exact False.elim (ne (List.mem_replicate.mp (List.mem_of_getElem? hi)).2)
    · obtain ⟨u,hu,nu,add⟩ := call_more hs hp ok hf h d
      obtain ⟨xs,ys,hx,hy,hi⟩ := ih (fun v hv => good v (List.mem_cons_of_mem _ hv)) s.left.toNat
      rw [run,run,h,hu]
      simp only [Int.not_lt.mpr hn,Int.not_lt.mpr nu,if_false,add,hx,hy,Except.map]
      refine ⟨_,_,rfl,rfl,?_⟩
      intro i c
      cases i with
      | zero => exact fun eq _ => eq
      | succ i => exact hi i c

#print axioms exec_more
#print axioms stableRun
end MDA.VisitStability
