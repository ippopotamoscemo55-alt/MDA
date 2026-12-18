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
  /-- `Map` con chiavi testuali, usata come valore senza alias. -/
  | map (kv : List (String × Val))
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
  | .arr _ | .obj _ | .map _ => true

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
  | some _, none | none, some _ => pure false
  | none, none => throwE .unsupported

def typeOf : Val → String
  | .undef => "undefined"
  | .null => "object"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .arr _ | .obj _ | .map _ => "object"

/-! ## Accesso -/

/- `ToPropertyKey` per i valori del sottoinsieme: gli array diventano
l'elenco dei loro elementi separati da virgole, `undefined` e `null` vuoti. -/
mutual
def toKey : Val → String
  | .str s => s
  | .num n => toString n
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .arr l => keys l
  | .obj _ => "[object Object]"
  | .map _ => "[object Map]"
def keys : List Val → String
  | [] => ""
  | [v] => elemKey v
  | v :: vs => elemKey v ++ "," ++ keys vs
def elemKey : Val → String
  | .undef | .null => ""
  | .str s => s
  | .num n => toString n
  | .bool b => if b then "true" else "false"
  | .arr l => keys l
  | .obj _ => "[object Object]"
  | .map _ => "[object Map]"
end

/-- `o[k]` e `o.k`: campo di un oggetto o indice di un array. -/
def get (o k : Val) : M Val :=
  match o, k with
  | .obj fs, .str k => pure ((fs.find? (·.1 == k)).map (·.2) |>.getD .undef)
  | .obj fs, .arr l => pure ((fs.find? (·.1 == keys l)).map (·.2) |>.getD .undef)
  | .arr xs, .num i => pure (if i < 0 then .undef else xs.getD i.toNat .undef)
  | .arr xs, .str "length" => pure (.num xs.length)
  | .str t, .str "length" => if t.any (·.toNat > 0xFFFF) then throwE .unsupported else pure (.num t.length)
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


/-! ### Map come valore, stringhe e array -/

/-- `m.has(k)`: le chiavi sono testuali, quindi una chiave di altro tipo è assente. -/
def mapHas (m k : Val) : M Bool :=
  match m, k with
  | .map kv, .str x => pure (kv.any (·.1 == x))
  | .map _, _ => pure false
  | _, _ => throwE .unsupported

def mapGetV (m k : Val) : M Val :=
  match m, k with
  | .map kv, .str x => pure ((kv.find? (·.1 == x)).map (·.2) |>.getD .undef)
  | .map _, _ => pure .undef
  | _, _ => throwE .unsupported

/-- `m.set(k,v)` su una Map appena creata: il traduttore lo ammette solo lì. -/
def mapSetV (m k v : Val) : M Val :=
  match m, k with
  | .map kv, .str x => pure (.map ((x, v) :: kv.filter (·.1 != x)))
  | _, _ => throwE .unsupported

/-- `new Map()` e `new Map(m)`. -/
def newMap : Option Val → M Val
  | none => pure (.map [])
  | some (.map kv) => pure (.map kv)
  | some _ => throwE .unsupported

/-- `Object.hasOwn(o,k)` con chiave testuale. -/
def hasOwn (o k : Val) : M Bool :=
  match o, k with
  | .obj fs, k => pure (fs.any (·.1 == toKey k))
  | _, _ => throwE .unsupported

/-- `+` fra numeri o fra stringhe. -/
def add (a b : Val) : M Val :=
  match a, b with
  | .num x, .num y => pure (.num (x + y))
  | .str x, .str y => pure (.str (x ++ y))
  | _, _ => throwE .unsupported

def sliceV (xs i : Val) : M Val :=
  match xs, i with
  | .arr l, .num n => if n < 0 then throwE .unsupported else pure (.arr (l.drop n.toNat))
  | _, _ => throwE .unsupported

/-- `String(v)` per gli elementi di `join`. -/
def joinPart : Val → M String
  | .undef | .null => pure ""
  | .str s => pure s
  | .num n => pure (toString n)
  | _ => throwE .unsupported

/-- `Array.prototype.join` sulle parti già convertite. -/
def joinWith (d : String) : List String → String
  | [] => ""
  | [a] => a
  | a :: as => a ++ d ++ joinWith d as

def joinV (xs sep : Val) : M Val :=
  match xs, sep with
  | .arr l, .str d => do
    let ps ← l.mapM joinPart
    pure (.str (joinWith d ps))
  | _, _ => throwE .unsupported

def mapArr (xs : Val) (f : Val → M Val) : M Val :=
  match xs with
  | .arr l => .arr <$> l.mapM f
  | _ => throwE .unsupported

/-! ### Variabili `let` modificate da funzioni annidate

Sono celle nell'ambiente con chiave `%nome`, che non è un identificatore:
il traduttore rifiuta le funzioni che usano anche la Map dell'ambiente. -/

def cellKey (x : String) : String := "%" ++ x
def cellInit (x : String) (v : Val) : M Unit :=
  modify fun s => { s with env := fun y => if y = cellKey x then some v else s.env y }
def incCell (x : String) : M Val := fun s =>
  match s.env (cellKey x) with
  | some (.num n) => .ok (.num (n + 1),
      { s with env := fun y => if y = cellKey x then some (.num (n + 1)) else s.env y })
  | _ => .error .unsupported

/-! ### Espressioni regolari

Sottoinsieme senza flag `u`, `i`, `m`, `y`: classi di caratteri, sequenze,
alternative, ripetizioni avide e ancore. Le posizioni sono punti di codice;
un testo con caratteri fuori dal piano di base dà `unsupported`, perché
JavaScript conterebbe due unità UTF-16. -/

inductive Re where
  | cls (neg : Bool) (rs : List (Nat × Nat))
  | seq (a b : Re)
  | alt (a b : Re)
  | rep (a : Re) (lo : Nat) (hi : Option Nat)
  | bol
  | eol
  | empty

abbrev K := List Char → Option (List Char)

def inCls (neg : Bool) (rs : List (Nat × Nat)) (c : Char) : Bool :=
  neg != rs.any (fun r => decide (r.1 ≤ c.toNat ∧ c.toNat ≤ r.2))

/-- Ripetizione avida; un'iterazione vuota è ammessa solo sotto il minimo,
come nella regola RepeatMatcher di ECMAScript. -/
def iter (m : List Char → K → Option (List Char)) : Nat → Nat → Option Nat → List Char → K → Option (List Char)
  | 0, _, _, _, _ => none
  | f + 1, lo, hi, s, k =>
    if hi = some 0 then k s else
    let more := m s (fun r => if lo > 0 || r.length < s.length then
      iter m f (lo - 1) (hi.map (· - 1)) r k else none)
    if lo = 0 then more.orElse (fun _ => k s) else more

/-- `n` è la lunghezza del testo intero, per le ancore. -/
def mat (n : Nat) : Re → List Char → K → Option (List Char)
  | .cls ng rs, c :: cs, k => if inCls ng rs c then k cs else none
  | .cls _ _, [], _ => none
  | .seq a b, s, k => mat n a s (fun r => mat n b r k)
  | .alt a b, s, k => (mat n a s k).orElse (fun _ => mat n b s k)
  | .rep a lo hi, s, k => iter (fun t k' => mat n a t k') (lo + s.length + 1) lo hi s k
  | .bol, s, k => if s.length = n then k s else none
  | .eol, s, k => if s = [] then k s else none
  | .empty, s, k => k s

def bmp (t : String) : M (List Char) :=
  if t.any (·.toNat > 0xFFFF) then throwE .unsupported else pure t.toList

/-- Prima corrispondenza a partire da ciascuna posizione: resto del testo. -/
def search (n : Nat) (re : Re) : List Char → Option (List Char × List Char)
  | [] => (mat n re [] some).map (fun r => ([], r))
  | c :: cs => match mat n re (c :: cs) some with
    | some r => some (c :: cs, r)
    | none => search n re cs

def reTest (re : Re) (v : Val) : M Val :=
  match v with
  | .str t => do let cs ← bmp t; pure (.bool (search cs.length re cs).isSome)
  | _ => throwE .unsupported

/-- `s.match(re)` con flag `g`: tutte le corrispondenze, `null` se nessuna. -/
def matchAll (n : Nat) (re : Re) : Nat → List Char → List String
  | 0, _ => []
  | f + 1, s => match search n re s with
    | none => []
    | some (st, r) =>
      let w := String.mk (st.take (st.length - r.length))
      if r.length < st.length then w :: matchAll n re f r
      else match r with
        | [] => [w]
        | _ :: r' => w :: matchAll n re f r'

def reMatchG (re : Re) (v : Val) : M Val :=
  match v with
  | .str t => do
    let cs ← bmp t
    match matchAll cs.length re (cs.length + 1) cs with
    | [] => pure .null
    | ws => pure (.arr (ws.map .str))
  | _ => throwE .unsupported

/-! ### Combinatori aggiunti -/
def isUndefE (a : M Val) : M Val := do
  match ← a with
  | .undef => pure (.bool true)
  | _ => pure (.bool false)
def condE (c a b : M Val) : M Val := do if toBool (← c) then a else b
def addE (a b : M Val) : M Val := binE add a b
def gtE (a b : M Val) : M Val := do
  match ← a, ← b with
  | .num x, .num y => pure (.bool (decide (y < x)))
  | _, _ => throwE .unsupported
def mapHasE (m k : M Val) : M Val := do let x ← m; let y ← k; pure (.bool (← mapHas x y))
def mapGetVE (m k : M Val) : M Val := do let x ← m; let y ← k; mapGetV x y
def mapSetVE (m k v : M Val) : M Val := do let x ← m; let y ← k; let z ← v; mapSetV x y z
def newMapE (a : Option (M Val)) : M Val := match a with
  | none => newMap none
  | some e => do newMap (some (← e))
def hasOwnE (o k : M Val) : M Val := do let x ← o; let y ← k; pure (.bool (← hasOwn x y))
def sliceE (xs i : M Val) : M Val := do let x ← xs; let y ← i; sliceV x y
def joinE (xs sep : M Val) : M Val := do let x ← xs; let y ← sep; joinV x y
def mapArrE (xs : M Val) (f : Val → M Val) : M Val := xs >>= fun x => mapArr x f
def objE (fs : List (String × M Val)) : M Val :=
  .obj <$> fs.mapM (fun p => do pure (p.1, ← p.2))
def reTestE (re : Re) (a : M Val) : M Val := a >>= reTest re
def reMatchGE (re : Re) (a : M Val) : M Val := a >>= reMatchG re
def incE (x : String) : M Val := incCell x
def cellE (x : String) : M Val := fun s =>
  match s.env (cellKey x) with
  | some v => .ok (v, s)
  | none => .error .unsupported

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

/-! ### Costrutti usati da `parse`

Celle con ambito: un array locale modificato solo con `push` vive in una cella
il cui valore precedente si ripristina all'uscita del blocco, così le chiamate
ricorsive non si sovrascrivono. Un'eccezione scarta comunque lo stato. -/

def cellSet (x : String) (v : Val) : M Unit :=
  modify fun s => { s with env := fun y => if y = cellKey x then some v else s.env y }
def cellRestore (x : String) (o : Option Val) : M Unit :=
  modify fun s => { s with env := fun y => if y = cellKey x then o else s.env y }

/-- `x++`: restituisce il valore precedente. -/
def postIncE (x : String) : M Val := fun s =>
  match s.env (cellKey x) with
  | some (.num n) => .ok (.num n,
      { s with env := fun y => if y = cellKey x then some (.num (n + 1)) else s.env y })
  | _ => .error .unsupported

/-- `xs.push(v)` su una cella array: restituisce la nuova lunghezza. -/
def pushE (x : String) (v : M Val) : M Val := do
  let w ← v
  match ← cellE x with
  | .arr l => cellSet x (.arr (l ++ [w])); pure (.num (l.length + 1))
  | _ => throwE .unsupported

/-- Dichiarazione di una cella con ambito: inizializza, esegue, ripristina. -/
def scopedS (x : String) (init : M Val) (k : Stmt) : Stmt := do
  let v ← init
  let old ← fun s => (.ok (s.env (cellKey x), s) : Except Exc _)
  cellSet x v
  let r ← k
  cellRestore x old
  pure r

/-- `while` con carburante: esaurito il carburante, `.fuel`. -/
def whileS (c : M Val) (b : Stmt) : Nat → Stmt
  | 0 => throwE .fuel
  | n + 1 => do
    if toBool (← c) then
      match ← b with
      | some v => pure (some v)
      | none => whileS c b n
    else pure none

/-- `new Map([[k, v], ...])` con chiavi stringa; l'ultima chiave ripetuta vince. -/
def newMapArr (v : Val) : M Val :=
  match v with
  | .arr ps => .map <$> ps.foldlM (fun kv p => match p with
      | .arr [.str k, w] => pure ((k, w) :: kv.filter (·.1 != k))
      | _ => throwE .unsupported) []
  | _ => throwE .unsupported
def newMapArrE (a : M Val) : M Val := a >>= newMapArr

/-- Chiamata con spread `f(...xs)`: `call` interpreta il valore funzione. -/
def spreadE (call : Val → Val → M Val) (f xs : M Val) : M Val := do
  let g ← f; let l ← xs
  match l with
  | .arr _ => call g l
  | _ => throwE .unsupported

#print axioms whileS


/-! ### Costrutti usati da concrete -/

/-- `xs.slice(i, j)` con indici non negativi. -/
def slice2V (xs i j : Val) : M Val :=
  match xs, i, j with
  | .arr l, .num a, .num b =>
    if a < 0 ∨ b < 0 then throwE .unsupported else pure (.arr ((l.drop a.toNat).take (b.toNat - a.toNat)))
  | _, _, _ => throwE .unsupported
def slice2E (xs i j : M Val) : M Val := do let x ← xs; let y ← i; let z ← j; slice2V x y z

/-- Letterale di array con spread: `true` espande un array, `false` aggiunge un elemento.
Gli elementi sono valutati da sinistra a destra. Lo spread di un valore che non è un array
dà `unsupported`. -/
def catE : List (Bool × M Val) → M Val
  | [] => pure (.arr [])
  | (sp, e) :: rest => do
    let v ← e
    let pre ← (if sp then (match v with | .arr l => pure l | _ => throwE .unsupported) else pure [v] : M (List Val))
    match ← catE rest with
    | .arr l => pure (.arr (pre ++ l))
    | _ => throwE .unsupported

#print axioms catE


/-! ### Costrutti usati dal confronto delle firme -/

/-- `x = e` su una cella: restituisce il valore assegnato. -/
def assignE (x : String) (e : M Val) : M Val := do let v ← e; cellSet x v; pure v

/-- `xs[i]` con `i` indice numerico: elemento di un array o carattere di una stringa
(unità UTF-16; un testo fuori dal piano di base dà `unsupported`). Fuori dai limiti, `undefined`. -/
def atV (o i : Val) : M Val :=
  match o, i with
  | .arr xs, .num n => pure (if n < 0 then .undef else xs.getD n.toNat .undef)
  | .str t, .num n =>
    if t.any (·.toNat > 0xFFFF) then throwE .unsupported
    else pure (if n < 0 then .undef else match t.data[n.toNat]? with
      | some c => .str (String.singleton c)
      | none => .undef)
  | _, _ => throwE .unsupported
def atE (o i : M Val) : M Val := do let x ← o; let y ← i; atV x y


/-! ### Costrutti usati da `signature`

`signature` vive dentro `run`: accumula i bit in una stringa, chiama `decide` su ogni modello con un
budget condiviso e, a LIMIT, riempie la coda con `?` e interrompe il ciclo. -/

/-- Chiamata a una funzione JavaScript separata: le sue variabili locali non vedono le celle del
chiamante, che tornano invariate al ritorno. Il contatore `left` è condiviso. -/
def callOut (m : M Val) : M Val := fun s =>
  match m { s with env := fun _ => none } with
  | .ok (v, s') => .ok (v, { s' with env := s.env })
  | .error e => .error e

/-- `budget = {left: n}`: un oggetto budget nuovo. -/
def setLeft (n : Int) : M Unit := modify fun s => { s with left := n }
/-- Lettura di `budget.left`. -/
def leftE : M Val := fun s => .ok (.num s.left, s)

/-- Esito di un'istruzione dentro un ciclo: prosegui, `break` o `return`. -/
inductive Ctl | next | brk | ret (v : Val)
abbrev LStmt := M Ctl
def lstmt (s : Stmt) : LStmt := do
  match ← s with
  | some v => pure (.ret v)
  | none => pure .next
def lseq (a b : LStmt) : LStmt := do
  match ← a with
  | .next => b
  | c => pure c
def brkS : LStmt := pure .brk
def lifS (c : M Val) (t e : LStmt) : LStmt := do if toBool (← c) then t else e

/-- `try { b } catch (e) { if (e !== LIMIT) throw e; h }`: solo LIMIT è intercettato, ogni altro
errore (carburante esaurito, `fail`, costrutto non supportato) si propaga. Il gestore riparte dallo
stato all'ingresso del blocco: JsLib non conserva lo stato al momento dell'eccezione, quindi il
gestore non deve leggere ciò che `b` modifica prima di LIMIT (in `signature` legge `bits`, che
cambia solo dopo il ritorno di `decide`). -/
def tryLimitS (b h : LStmt) : LStmt := fun s =>
  match b s with
  | .error .limit => h s
  | r => r

/-- `for (let x of xs)` con `break` e `return` nel corpo. -/
def forOfL (xs : Val) (b : Val → LStmt) : Stmt :=
  match xs with
  | .arr l => go l
  | _ => throwE .unsupported
where
  go : List Val → Stmt
    | [] => pure none
    | v :: vs => do
      match ← b v with
      | .next => go vs
      | .brk => pure none
      | .ret r => pure (some r)

/-- `s.padEnd(n, c)` con `c` di un carattere. -/
def padEndV (s n c : Val) : M Val :=
  match s, n, c with
  | .str x, .num k, .str y =>
    match y.data with
    | [ch] => pure (.str (x ++ String.mk (List.replicate (k.toNat - x.length) ch)))
    | _ => throwE .unsupported
  | _, _, _ => throwE .unsupported
def padEndE (s n c : M Val) : M Val := do padEndV (← s) (← n) (← c)

#print axioms forOfL


/-! ### Costrutti usati da `witness` -/

/-- `xs.filter(f)`: `f` è valutata su ogni elemento, in ordine; restano quelli con esito vero. -/
def filterL (f : Val → M Val) : List Val → M (List Val)
  | [] => pure []
  | v :: vs => do
    let b ← f v
    let r ← filterL f vs
    pure (if toBool b then v :: r else r)
def filterArrE (xs : M Val) (f : Val → M Val) : M Val := do
  match ← xs with
  | .arr l => pure (.arr (← filterL f l))
  | _ => throwE .unsupported

end MDA.Js
