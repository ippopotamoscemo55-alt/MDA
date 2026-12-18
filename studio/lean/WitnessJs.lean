-- Generato da extract.js: non modificare a mano.
-- Sorgente: engine.js, sha256 0287b6d0754f5eb96f923604b772d6f35832d72c22bdf11bc611ce65867ab0e0
import JsLib
namespace MDA.WitnessJs
open MDA.Js

def witness (fuel : Nat) (j_s : Val) : M Val :=
  body (ret (objE [("n", getE (getE (pure j_s) (lit (.str "m"))) (lit (.str "length"))), ("opens", mapArrE (getE (pure j_s) (lit (.str "O"))) (fun j_o => filterArrE (getE (pure j_s) (lit (.str "X"))) (fun j_i => binE band (binE shl (lit (.num 1)) (pure j_i)) (pure j_o))))]))

#print axioms witness

end MDA.WitnessJs
