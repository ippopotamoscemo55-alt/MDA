-- Generato da extract.js: non modificare a mano.
-- Sorgente: engine.js, sha256 0287b6d0754f5eb96f923604b772d6f35832d72c22bdf11bc611ce65867ab0e0
import JsLib
namespace MDA.CompareJs
open MDA.Js

def check (j_witness : Val → M Val) (j_pool : Val) (fuel : Nat) (j_a : Val) (j_b : Val) : M Val :=
  body (letS (lit (.bool false)) fun _cell => seq (cellInit "unknown" _cell *> skip) (seq (letS (lit (.num 0)) fun _cell => seq (cellInit "i" _cell *> skip) (whileS (ltE (cellE "i") (getE (pure j_a) (lit (.str "length")))) (seq (seq (ifS (andE (eqE (atE (pure j_a) (cellE "i")) (lit (.str "1"))) (eqE (atE (pure j_b) (cellE "i")) (lit (.str "0")))) (ret (objE [("status", lit (.str "refuted")), ("witness", (atE (pure j_pool) (cellE "i")) >>= fun _c15210_0 => j_witness _c15210_0)])) (skip)) (ifS (andE (andE (neE (atE (pure j_a) (cellE "i")) (lit (.str "0"))) (neE (atE (pure j_b) (cellE "i")) (lit (.str "1")))) (orE (eqE (atE (pure j_a) (cellE "i")) (lit (.str "?"))) (eqE (atE (pure j_b) (cellE "i")) (lit (.str "?"))))) (exprS (assignE "unknown" (lit (.bool true)))) (skip))) (exprS (incE "i"))) fuel)) (ret (objE [("status", condE (cellE "unknown") (lit (.str "unknown")) (lit (.str "bounded")))]))))

#print axioms check

end MDA.CompareJs
