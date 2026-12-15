import WitnessJs
import Signature
/-!
Il testimone di un controesempio. `witness(s)` di engine.js, estratto, restituisce il numero di punti
e gli aperti come liste di punti. Da questi due dati si ricostruisce lo stesso spazio finito
(`decode_witness`), e il confronto estratto passa a `witness` proprio il modello di indice uguale al
primo controesempio (`compare_witness`).
-/
namespace MDA.WitnessLink
open MDA.Js MDA.Core

theorem shl_num (a b : Int) (s : St) :
    shl (.num a) (.num b) s = .ok (signed ((((a % two32).toNat) <<< (((b % two32).toNat) % 32)) % 4294967296), s) := rfl
theorem band_num (a b : Int) (s : St) :
    band (.num a) (.num b) s = .ok (signed (((a % two32).toNat) &&& ((b % two32).toNat)), s) := rfl

/-- Il test di appartenenza scritto in `witness`: `(1 << i) & k`. -/
def pick (k i : Val) : M Val := binE band (binE shl (lit (.num 1)) (pure i)) (pure k)

def pv (k i : Nat) : Val :=
  signed ((((1 : Int) % two32).toNat <<< (((i : Int) % two32).toNat % 32)) % 4294967296 |> fun x =>
    (((match signed x with | .num y => y | _ => 0) % two32).toNat) &&& (((k : Int) % two32).toNat))

theorem signed_num (x : Nat) : ∃ y, signed x = .num y := ⟨_, rfl⟩

theorem pick_run (k i : Nat) (s : St) : pick (.num k) (.num i) s = .ok (pv k i, s) := by
  simp only [pick, binE_run, lit_run, pure_run, thenR_ok, shl_num]
  obtain ⟨y, hy⟩ := signed_num ((((1 : Int) % two32).toNat <<< (((i : Int) % two32).toNat % 32)) % 4294967296)
  rw [hy, band_num, pv]; simp only [hy]

/-- `(1 << i) & k` è vero esattamente quando il bit `i` di `k` vale 1, per i punti e gli aperti
degli spazi del catalogo (al più cinque punti). -/
theorem pv_bit : ∀ (i : Fin 5) (k : Fin 32), toBool (pv k.val i.val) = k.val.testBit i.val := by decide

theorem filterL_pure (f : Val → M Val) (g : Val → Bool) :
    ∀ (l : List Val), (∀ v ∈ l, ∀ s, ∃ w, f v s = .ok (w, s) ∧ toBool w = g v) →
      ∀ s, filterL f l s = .ok (l.filter g, s) := by
  intro l
  induction l with
  | nil => intro _ s; rfl
  | cons v vs ih =>
    intro h s
    obtain ⟨w, hw, hb⟩ := h v (by simp) s
    show (f v >>= fun b => filterL f vs >>= fun r => pure (if toBool b then v :: r else r)) s = _
    rw [bind_run, hw, thenR_ok, bind_run, ih (fun u hu => h u (by simp [hu])) s, thenR_ok, pure_run, hb]
    simp only [List.filter_cons]

theorem mapM_pure (f : Val → M Val) (g : Val → Val) :
    ∀ (l : List Val), (∀ v ∈ l, ∀ s, f v s = .ok (g v, s)) → ∀ s, l.mapM f s = .ok (l.map g, s) := by
  intro l
  induction l with
  | nil => intro _ s; rfl
  | cons v vs ih =>
    intro h s
    rw [List.mapM_cons]
    show (f v >>= fun a => vs.mapM f >>= fun as => pure (a :: as)) s = _
    rw [bind_run, h v (by simp) s, thenR_ok, bind_run, ih (fun u hu => h u (by simp [hu])) s]; rfl

theorem filterArrE_run (xs : M Val) (f : Val → M Val) (s : St) (l : List Val) (s1 : St)
    (hx : xs s = .ok (.arr l, s1)) : filterArrE xs f s = thenR (filterL f l s1) fun r s => .ok (.arr r, s) := by
  unfold filterArrE; rw [bind_run, hx, thenR_ok]; dsimp only; rw [bind_run]; rfl

theorem get_arr_len (l : List Val) (s : St) : Js.get (.arr l) (.str "length") s = .ok (.num l.length, s) := rfl

def nums (l : List Nat) : Val := .arr (l.map fun (v : Nat) => Val.num ↑v)

/-- Gli aperti come li mostra `witness`: per ogni maschera, i punti che contiene. -/
def opensV (n : Nat) (O : List Nat) : Val := .arr (O.map fun k => nums ((List.range n).filter (fun i => k.testBit i)))

/-- I campi letti da `witness` sull'oggetto modello: `m` con un elemento per punto, `X` i punti,
`O` le maschere degli aperti. Il modello prodotto da `model(m)` in engine.js li ha. -/
structure Shows (o : Val) (n : Nat) (O : List Nat) : Prop where
  size : n ≤ 5
  masks : ∀ k ∈ O, k < 32
  m : ∃ ms : List Val, ms.length = n ∧ ∀ s, get o (.str "m") s = .ok (.arr ms, s)
  X : ∀ s, get o (.str "X") s = .ok (nums (List.range n), s)
  O : ∀ s, get o (.str "O") s = .ok (nums O, s)

theorem witness_spec (o : Val) (n : Nat) (O : List Nat) (h : Shows o n O) (fuel : Nat) (s : St) :
    WitnessJs.witness fuel o s = .ok (.obj [("n", .num n), ("opens", opensV n O)], s) := by
  obtain ⟨ms, hl, hm⟩ := h.m
  simp only [WitnessJs.witness, body_run, ret_run, CompareLink.objE_two, getE_run, pure_run, lit_run, thenR_ok, hm,
    get_arr_len, hl, mapArrE_run, h.O, nums, mapArr_arr]
  rw [mapM_pure _ (fun v => match v with
      | .num k => nums ((List.range n).filter (fun i => k.toNat.testBit i)) | _ => .undef)]
  · simp only [thenR_ok, optR_some, opensV, List.map_map]
    congr
  · intro v hv s
    simp only [List.mem_map] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    rw [filterArrE_run _ _ s (List.map (fun (v : Nat) => Val.num ↑v) (List.range n)) s (by rw [getE_run]; simp [h.X, nums])]
    rw [filterL_pure _ (fun v => match v with | .num i => k.testBit i.toNat | _ => false)]
    · simp only [thenR_ok, List.filter_map]; rfl
    · intro v hv s
      simp only [List.mem_map, List.mem_range] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      refine ⟨pv k i, pick_run k i s, ?_⟩
      have := pv_bit ⟨i, by have := h.size; omega⟩ ⟨k, h.masks k hk⟩
      simpa using this


/-- Maschera di una lista di punti visualizzata. -/
def maskOf : List Val → Nat
  | [] => 0
  | .num i :: r => 2 ^ i.toNat + maskOf r
  | _ :: r => maskOf r

/-- Lettura del testimone: numero di punti e aperti come maschere. -/
def decodeW : Val → Option Core.Space
  | .obj [("n", .num n), ("opens", .arr os)] =>
    some ⟨n.toNat, os.map fun o => match o with | .arr pts => maskOf pts | _ => 0⟩
  | _ => none

theorem mask_filter_fin : ∀ (n : Fin 6) (k : Fin 32), k.val < 2 ^ n.val →
    maskOf (((List.range n.val).filter (fun i => k.val.testBit i)).map fun (v : Nat) => Val.num ↑v) = k.val := by
  decide

/-- Da `n` e dagli aperti visualizzati si ricostruisce esattamente lo spazio. -/
theorem decode_witness (n : Nat) (O : List Nat) (hn : n ≤ 5) (hO : ∀ k ∈ O, k < 2 ^ n) :
    decodeW (.obj [("n", .num n), ("opens", opensV n O)]) = some ⟨n, O⟩ := by
  simp only [decodeW, opensV, List.map_map, Int.toNat_ofNat, Option.some.injEq, Core.Space.mk.injEq, true_and]
  conv => rhs; rw [← List.map_id O]
  apply List.map_congr_left
  intro k hk
  have h32 : k < 32 := Nat.lt_of_lt_of_le (hO k hk) (Nat.pow_le_pow_right (by omega) hn)
  simp only [Function.comp, nums, id]
  exact mask_filter_fin ⟨n, by omega⟩ ⟨k, h32⟩ (hO k hk)

#print axioms witness_spec
#print axioms decode_witness

private theorem charBound (l : List Char) (h : ∀ c ∈ l, c = '0' ∨ c = '1' ∨ c = '?')
    (i j : String.Pos) : (String.utf8GetAux l i j).toNat ≤ 65535 := by
  induction l generalizing i with
  | nil => exact (by decide : (default : Char).toNat ≤ 65535)
  | cons c cs ih =>
    rw [String.utf8GetAux]
    split
    · rcases h c (by simp) with rfl | rfl | rfl <;> decide
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

private theorem ascii (s : String) (h : CompareLink.Bits s) (i : String.Pos) :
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

theorem atV_arr (os : List Val) (j : Nat) (s : St) : atV (.arr os) (.num j) s = .ok (os.getD j .undef, s) := by
  simp [atV]

open CompareLink Signature in
/-- Se il confronto estratto, con il `witness` estratto e il catalogo nell'ordine delle firme,
restituisce `refuted`, il testimone mostrato è quello del primo modello in cui la premessa vale e la
conclusione no, e da `n` e dagli aperti mostrati si ricostruisce proprio quel modello. -/
theorem compare_witness (p q : Formula) (ms : List Core.Space) {left right : String}
    (l : Certified p ms left) (rgt : Certified q ms right)
    (valid : ∀ m ∈ ms, m.valid = true)
    (hp : p.ok (fun _ => none) = true) (hq : q.ok (fun _ => none) = true)
    (os : List Val)
    (shows : ∀ (i : Nat) (hi : i < ms.length), Shows (os.getD i .undef) ms[i].n ms[i].opens ∧ ∀ k ∈ ms[i].opens, k < 2 ^ ms[i].n)
    (fuel steps : Nat) {st st' : St} {v : Val}
    (ran : CompareJs.check (WitnessJs.witness fuel) (.arr os) steps (.str left) (.str right) st =
      .ok (.obj [("status", .str "refuted"), ("witness", v)], st')) :
    ∃ (i : Nat) (hi : i < ms.length), (∀ j < i, ¬ Ref left right j) ∧ decodeW v = some ms[i] ∧
      General.satisfies (Transfer.space ms[i] (valid _ (List.getElem_mem hi))) p ∧
      ¬ General.satisfies (Transfer.space ms[i] (valid _ (List.getElem_mem hi))) q := by
  rcases check_spec _ _ steps (ascii _ l.bits 0) (ascii _ rgt.bits 0) ran with
    ⟨i, hi, ref, first, o, w, s1, s2, s3, ha, hw, hr⟩ | ⟨_, _, hr⟩ | ⟨_, hr⟩
  · have him : i < ms.length := by simpa [l.len] using hi
    rw [atV_arr] at ha
    obtain ⟨rfl, -⟩ : o = os.getD i .undef ∧ s2 = s1 := by cases ha; exact ⟨rfl, rfl⟩
    obtain ⟨hs, hb⟩ := shows i him
    rw [witness_spec _ _ _ hs] at hw
    simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    have hv : v = .obj [("n", .num ms[i].n), ("opens", opensV ms[i].n ms[i].opens)] := by
      simp only [Val.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hr; exact hr
    have hm := valid ms[i] (List.getElem_mem him)
    obtain ⟨yes, no⟩ := refuted_sound l.sound rgt.sound ref
    simp [truth, him] at yes no
    refine ⟨i, him, first, by rw [hv, decode_witness _ _ hs.size hb], (Transfer.transfer hm p hp).mp yes, ?_⟩
    intro h
    have ht := (Transfer.transfer hm q hq).mpr h
    simp [no] at ht
  · simp at hr
  · simp at hr

#print axioms compare_witness
end MDA.WitnessLink
