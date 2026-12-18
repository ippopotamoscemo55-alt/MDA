import GenLink
/-!
Terminazione di `concrete` estratto: su ogni albero `TV` esiste un carburante oltre il quale `concrete`
termina con `concreteV` senza cambiare lo stato. Riguarda la sola sostituzione dei generatori
(produzione identica); la generazione di nuove varianti con le regole termina per `depth`, `max`
e budget di `run`, ed è separata.
-/
namespace MDA.GenLink
open MDA.Js MDA.Validate MDA.ValidateLink

set_option hygiene false in
macro "crung" : tactic => `(tactic| simp only [isArray, Bool.not_true, Bool.not_false, condR_true, condR_false, optR_some, optR_none,
  thenR_ok, get_arr_1, get_arr_3, get_arr_zero, cquant_run, slice2E_run, slice2V_03, sliceE_run, sliceV_1, lit_run, pure_run,
  bind_run, getE_run, mapArrE_run, mapArr_arr, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, catE_one_run,
  catE_spread_run, catE_nil_run, mapHas_str, List.drop_one, List.tail_cons])

def Tot (gl : List (String × Val)) (t : Val) (n : Nat) : Prop :=
  ∀ st, ConcreteJs.concrete n t (.map gl) st = .ok (concreteV gl t, st)

theorem concrete_undef (gl : List (String × Val)) (n : Nat) : Tot gl .undef (n + 1) := by
  intro st; rw [ConcreteJs.concrete.eq_2]; js_run; crung; rfl

theorem bound_list {P : Val → Nat → Prop} :
    ∀ args : List Val, (∀ v ∈ args, ∃ N, ∀ f, N ≤ f → P v f) → ∃ N, ∀ v ∈ args, ∀ f, N ≤ f → P v f
  | [], _ => ⟨0, fun _ h => by simp at h⟩
  | a :: as, h => by
    obtain ⟨Na, ha⟩ := h a (by simp)
    obtain ⟨Ns, hs⟩ := bound_list as (fun v hv => h v (by simp [hv]))
    refine ⟨max Na Ns, fun v hv f hf => ?_⟩
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ha f (Nat.le_trans (Nat.le_max_left _ _) hf)
    · exact hs v hv f (Nat.le_trans (Nat.le_max_right _ _) hf)

theorem concrete_mapM_tot (gl : List (String × Val)) (n : Nat) :
    ∀ (args : List Val), (∀ v ∈ args, Tot gl v n) → ∀ s,
      (args.mapM (fun j_v => (do
        let c0 ← pure j_v
        let c1 ← pure (Val.map gl)
        ConcreteJs.concrete n c0 c1 : M Val)) : M (List Val)) s = .ok (args.map (concreteV gl), s) := by
  intro args
  induction args with
  | nil => intro _ s; rfl
  | cons a as iha =>
    intro ht s
    rw [mapM_cons_val]
    simp only [bind_run, pure_run, thenR_ok, ht a (by simp) s, iha (fun v hv => ht v (by simp [hv])) s]
    rfl

/-- Terminazione di `concrete`: su ogni albero `TV`, da un carburante in poi, `concrete` estratto
termina restituendo `concreteV` e senza cambiare lo stato. La soglia cresce con la profondità. -/
theorem concrete_total (gl : List (String × Val)) : ∀ t, TV t → ∃ N, ∀ fuel, N ≤ fuel → Tot gl t fuel := by
  intro t ht
  induction ht with
  | leaf x =>
    refine ⟨1, fun fuel hf st => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    rw [ConcreteJs.concrete.eq_2]; js_run; crung; rfl
  | node op args hargs ih =>
    obtain ⟨N, hN⟩ := bound_list args ih
    refine ⟨N + 2, fun fuel hf st => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have hn : ∀ v ∈ args, Tot gl v n := fun v hv => hN v hv n (by omega)
    have hu : Tot gl .undef n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact concrete_undef gl m
    rw [ConcreteJs.concrete.eq_2]; js_run
    by_cases hgen : (gl.any fun x => x.fst == op) = true
    · crung; simp only [hgen, condR_true, thenR_thenR]
      rcases args with _ | ⟨x, rest⟩
      · simp only [List.getD_nil, hu st, thenR_ok, optR_some, concreteV_gen_nil hgen]; rfl
      · simp only [List.getD_cons_zero, hn x (by simp) st, thenR_ok, optR_some, concreteV_gen x rest hgen]
    · rw [Bool.not_eq_true] at hgen
      crung; simp only [hgen, condR_false, thenR_ok, optR_none, Js.toBool]
      by_cases hq : (decide ("all" = op) || decide ("ex" = op)) = true
      · simp only [hq, condR_true, thenR_thenR]
        have h2 : isQuantV (.str op) = true := by
          simp only [isQuantV, Bool.or_eq_true, beq_iff_eq]
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hq; rcases hq with e | e <;> simp [← e]
        rcases args with _ | ⟨x, _ | ⟨k, _ | ⟨b, rest⟩⟩⟩
        all_goals simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil]
        all_goals first
          | (simp only [hn b (by simp) st, thenR_ok, optR_some, concreteV_quant x k b rest hgen h2]; rfl)
          | (simp only [hu st, thenR_ok, optR_some]; rw [concreteV_quant_short _ (by simp) hgen h2]
             have : concreteV gl .undef = .undef := by rw [concreteV.eq_def]
             rw [this]; rfl)
      · rw [Bool.not_eq_true] at hq
        simp only [hq, condR_false, thenR_ok, optR_none, thenR_thenR]
        rw [concrete_mapM_tot gl n args hn st]
        simp only [thenR_ok, optR_some, List.append_nil]
        have h2 : isQuantV (.str op) = false := by
          simp only [isQuantV, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hq
          exact ⟨fun e => hq.1 e.symm, fun e => hq.2 e.symm⟩
        rw [concreteV_op args hgen h2]

#print axioms concrete_total
end MDA.GenLink
