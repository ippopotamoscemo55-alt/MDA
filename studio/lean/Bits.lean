/-!
P0.3 · operazioni bit a bit a 32 bit di engine.js.

ECMAScript applica `&`, `|`, `^`, `~` e `<<` agli interi con segno a 32 bit
(ToInt32, complemento a due, conteggio di scorrimento modulo 32) e restituisce
il valore con segno come Number. `Int32` di Lean ha la stessa rappresentazione:
`js n` è ToInt32 di un intero non negativo e `.toInt` è il Number risultante.

Gli spazi di spaces.json hanno al più cinque punti: punti < 5, insiemi < 32.
Le famiglie esistono fino a tre punti: insiemi < 8, famiglie < 256. In questi
intervalli ogni espressione di `decide` coincide con l'operazione su `Nat`
usata da `Tables.valT` e `Tables.runT`. Le uguaglianze sono verificate dal
kernel con `decide` su tutti i casi.
-/
namespace MDA.Bits

set_option maxRecDepth 100000

def js (n : Nat) : Int32 := Int32.ofNat n

/-- `1 << u` (sing). -/
theorem sing : ∀ u : Fin 5, (js 1 <<< js u.val).toInt = ((1 <<< u.val : Nat) : Int) := by decide

/-- `full ^ u` (neg, cl, closed). -/
theorem xor : ∀ a b : Fin 32, (js a.val ^^^ js b.val).toInt = ((a.val ^^^ b.val : Nat) : Int) := by decide

/-- `u & v` (meet). -/
theorem and : ∀ a b : Fin 32, (js a.val &&& js b.val).toInt = ((a.val &&& b.val : Nat) : Int) := by decide

/-- `u | v` (join). -/
theorem or : ∀ a b : Fin 32, (js a.val ||| js b.val).toInt = ((a.val ||| b.val : Nat) : Int) := by decide

/-- `Boolean((1 << u) & v)` (in). -/
theorem mem : ∀ (u : Fin 5) (v : Fin 32),
    ((js 1 <<< js u.val) &&& js v.val).toInt ≠ 0 ↔ v.val.testBit u.val = true := by decide

/-- `Boolean(f & (1 << u))` (@member, famiglie fino a tre punti). -/
theorem member : ∀ (u : Fin 8) (f : Fin 256),
    (js f.val &&& (js 1 <<< js u.val)).toInt ≠ 0 ↔ f.val.testBit u.val = true := by decide

/-- `(u & ~v) === 0` (sub). -/
theorem sub : ∀ a b : Fin 32,
    (js a.val &&& ~~~ js b.val).toInt = 0 ↔ (a.val &&& b.val) = a.val := by decide

/-- `(u & v) === 0` (disj). -/
theorem disj : ∀ a b : Fin 32, (js a.val &&& js b.val).toInt = 0 ↔ (a.val &&& b.val) = 0 := by decide

/-- Controllo negativo: oltre 31 bit lo scorrimento di JavaScript si riavvolge. -/
theorem wrap : (js 1 <<< js 32).toInt = 1 := by decide

#print axioms member

end MDA.Bits
