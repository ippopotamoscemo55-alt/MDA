/-!
Semantica del sottoinsieme di JavaScript usato da `decide` in engine.js.

Il traduttore `extract.js` legge engine.js con acorn e genera Lean che usa
soltanto le definizioni di questo file. Ogni definizione segue la regola
ECMAScript corrispondente per i valori che il sottoinsieme può produrre:

* valori: undefined, booleani, numeri interi, stringhe, array, oggetti con
  campi testuali; i numeri sono interi perché il sottoinsieme non divide e non
  produce frazioni;
* `ToBoolean`, `===`, `typeof`, accesso a campi e indici, `ToInt32` e gli
  operatori bit a bit `& | ^ ~ <<` in complemento a due a 32 bit;
* stato: la `Map` dell'ambiente e il contatore `budget.left`;
* eccezioni: `LIMIT`, `fail(...)`, fine del contatore di ricorsione del
  modello (`fuel`) e costrutti fuori dal sottoinsieme (`unsupported`).

Ciò che resta da fidarsi: acorn, il traduttore sintattico e la corrispondenza
di queste regole con la specifica ECMAScript.
-/
namespace MDA.Js

inductive Val where
  | undef
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Val)
  | obj (fields : List (String × Val))
deriving Repr, Inhabited

inductive Exc | limit | fail | fuel | unsupported
deriving Repr, DecidableEq

structure St where
  env : String → Option Val
  left : Int

abbrev M := StateT St (Except Exc)

def throwE {α} (e : Exc) : M α := fun _ => .error e

/-! ## Conversioni -/

def toBool : Val → Bool
  | .undef => false
  | .bool b => b
  | .num n => n != 0
  | .str s => s != ""
  | .arr _ | .obj _ => true

def two32 : Int := 4294967296
def two31 : Int := 2147483648

/-- ToInt32 di un intero: riduzione modulo 2^32 nell'intervallo con segno. -/
def wrap (n : Int) : Int := let r := n % two32; if r ≥ two31 then r - two32 else r

/-- ToInt32 come numero naturale senza segno a 32 bit. -/
def u32 : Val → Except Exc Nat
  | .num n => .ok (n % two32).toNat
  | .undef => .ok 0
  | .bool b => .ok (if b then 1 else 0)
  | _ => .error .unsupported

def signed (r : Nat) : Val := .num (wrap r)

def band (a b : Val) : M Val := fun s => do let x ← u32 a; let y ← u32 b; pure (signed (x &&& y), s)
def bor (a b : Val) : M Val := fun s => do let x ← u32 a; let y ← u32 b; pure (signed (x ||| y), s)
def bxor (a b : Val) : M Val := fun s => do let x ← u32 a; let y ← u32 b; pure (signed (x ^^^ y), s)
def bnot (a : Val) : M Val := fun s => do let x ← u32 a; pure (signed (x ^^^ 4294967295), s)
def shl (a b : Val) : M Val := fun s => do
  let x ← u32 a; let y ← u32 b; pure (signed ((x <<< (y % 32)) % 4294967296), s)

/-- Uguaglianza stretta `===` sui valori primitivi del sottoinsieme. -/
def strictEq : Val → Val → M Bool
  | .undef, .undef => pure true
  | .bool a, .bool b => pure (a == b)
  | .num a, .num b => pure (a == b)
  | .str a, .str b => pure (a == b)
  | .undef, .bool _ | .undef, .num _ | .undef, .str _
  | .bool _, .undef | .bool _, .num _ | .bool _, .str _
  | .num _, .undef | .num _, .bool _ | .num _, .str _
  | .str _, .undef | .str _, .bool _ | .str _, .num _ => pure false
  | _, _ => throwE .unsupported

def typeofIs (tag : String) : Val → Bool
  | .undef => tag == "undefined"
  | .bool _ => tag == "boolean"
  | .num _ => tag == "number"
  | .str _ => tag == "string"
  | .arr _ | .obj _ => tag == "object"

/-! ## Accesso -/

/-- `o[k]` e `o.k`: campo di un oggetto o indice di un array. -/
def get (o k : Val) : M Val :=
  match o, k with
  | .obj fs, .str k => pure ((fs.find? (·.1 == k)).map (·.2) |>.getD .undef)
  | .arr xs, .num i => pure (if i < 0 then .undef else xs.getD i.toNat .undef)
  | .arr xs, .str "length" => pure (.num xs.length)
  | _, _ => throwE .unsupported

def isArray : Val → Bool | .arr _ => true | _ => false

def includes (xs v : Val) : M Bool :=
  match xs with
  | .arr l => l.anyM (fun w => strictEq w v)
  | _ => throwE .unsupported

/-! ## Stato -/

def mapGet (k : Val) : M Val := fun s =>
  match k with
  | .str x => .ok ((s.env x).getD .undef, s)
  | _ => .error .unsupported

def mapSet (k v : Val) : M Unit := fun s =>
  match k with
  | .str x => .ok ((), { s with env := fun y => if y = x then some v else s.env y })
  | _ => .error .unsupported

/-- `--budget.left` restituisce il nuovo valore. -/
def decLeft : M Int := fun s => .ok (s.left - 1, { s with left := s.left - 1 })

/-! ## Controllo: un'istruzione restituisce `some v` se esegue `return v`. -/

abbrev Stmt := M (Option Val)

def seq (a b : Stmt) : Stmt := do
  match ← a with
  | some v => pure (some v)
  | none => b

/-- `for (const v of xs) body`, con uscita anticipata su `return`. -/
def forOf (xs : Val) (body : Val → Stmt) : Stmt :=
  match xs with
  | .arr l => go l
  | _ => throwE .unsupported
where
  go : List Val → Stmt
    | [] => pure none
    | v :: vs => seq (body v) (go vs)

/-- Destrutturazione `const [a, b, ...] = xs`. -/
def nth (xs : Val) (i : Nat) : M Val :=
  match xs with
  | .arr l => pure (l.getD i .undef)
  | _ => throwE .unsupported

end MDA.Js
