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
  | null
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
  | .undef | .null => false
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
  | .undef | .null => .ok 0
  | .bool b => .ok (if b then 1 else 0)
  | _ => .error .unsupported

def signed (r : Nat) : Val := .num (wrap r)

def band (a b : Val) : M Val := fun s => do let x ← u32 a; let y ← u32 b; pure (signed (x &&& y), s)
def bor (a b : Val) : M Val := fun s => do let x ← u32 a; let y ← u32 b; pure (signed (x ||| y), s)
def bxor (a b : Val) : M Val := fun s => do let x ← u32 a; let y ← u32 b; pure (signed (x ^^^ y), s)
def bnot (a : Val) : M Val := fun s => do let x ← u32 a; pure (signed (x ^^^ 4294967295), s)
def shl (a b : Val) : M Val := fun s => do
  let x ← u32 a; let y ← u32 b; pure (signed ((x <<< (y % 32)) % 4294967296), s)

/-- Tag di tipo usato per `===` sui primitivi; `none` per array e oggetti. -/
def prim : Val → Option (Nat × String × Int)
  | .undef => some (0, "", 0)
  | .null => some (1, "", 0)
  | .bool b => some (2, "", if b then 1 else 0)
  | .num n => some (3, "", n)
  | .str s => some (4, s, 0)
  | _ => none

/-- Uguaglianza stretta `===` sui valori primitivi del sottoinsieme. -/
def strictEq (a b : Val) : M Bool :=
  match prim a, prim b with
  | some p, some q => pure (p == q)
  | _, _ => throwE .unsupported

def typeOf : Val → String
  | .undef => "undefined"
  | .null => "object"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .arr _ | .obj _ => "object"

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

/-! ## Combinatori generati da extract.js -/

def ret (e : M Val) : Stmt := some <$> e
def skip : Stmt := pure none
def exprS (e : M Val) : Stmt := e *> pure none
def letS (e : M Val) (k : Val → Stmt) : Stmt := e >>= k
def ifS (c : M Val) (t e : Stmt) : Stmt := do if toBool (← c) then t else e
def body (b : Stmt) : M Val := do
  match ← b with
  | some v => pure v
  | none => pure .undef

def lit (v : Val) : M Val := pure v
def notE (a : M Val) : M Val := do pure (.bool !(toBool (← a)))
def andE (a b : M Val) : M Val := do let u ← a; if toBool u then b else pure u
def orE (a b : M Val) : M Val := do let u ← a; if toBool u then pure u else b
def eqE (a b : M Val) : M Val := do let x ← a; let y ← b; pure (.bool (← strictEq x y))
def neE (a b : M Val) : M Val := do let x ← a; let y ← b; pure (.bool !(← strictEq x y))
def ltE (a b : M Val) : M Val := do
  match ← a, ← b with
  | .num x, .num y => pure (.bool (decide (x < y)))
  | _, _ => throwE .unsupported
def binE (f : Val → Val → M Val) (a b : M Val) : M Val := do let x ← a; let y ← b; f x y
def unE (f : Val → M Val) (a : M Val) : M Val := a >>= f
def typeofE (a : M Val) : M Val := do pure (.str (typeOf (← a)))
def getE (o k : M Val) : M Val := do let x ← o; let y ← k; get x y
def arrE (es : List (M Val)) : M Val := .arr <$> es.mapM id
def isArrayE (a : M Val) : M Val := do pure (.bool (isArray (← a)))
def includesE (xs v : M Val) : M Val := do let l ← xs; let w ← v; pure (.bool (← includes l w))
def mapGetE (k : M Val) : M Val := k >>= mapGet
def mapSetE (k v : M Val) : M Val := do let x ← k; let y ← v; mapSet x y; pure .undef
def decLeftE : M Val := .num <$> decLeft
def boolE (a : M Val) : M Val := do pure (.bool (toBool (← a)))
def resetEnv : M Unit := modify fun s => { s with env := fun _ => none }

/-- `switch` con ricaduta fra i casi; `default` solo in ultima posizione. -/
def switchS (d : M Val) (cases : List (M Val × Stmt)) (dflt : Stmt) : Stmt := do
  let v ← d
  go v cases
where
  run : List (M Val × Stmt) → Stmt
    | [] => dflt
    | (_, b) :: cs => seq b (run cs)
  go (v : Val) : List (M Val × Stmt) → Stmt
    | [] => dflt
    | (t, b) :: cs => do
      if ← strictEq v (← t) then seq b (run cs) else go v cs

#print axioms switchS

end MDA.Js
