-- Generato da extract.js: non modificare a mano.
-- Sorgente: engine.js, sha256 0287b6d0754f5eb96f923604b772d6f35832d72c22bdf11bc611ce65867ab0e0
-- Omesso (variabile esterna esclusa dal preset): used+=3000000-budget.left;
import JsLib
namespace MDA.SignatureJs
open MDA.Js

def signature (j_pool : Val) (j_decide : Val → Val → M Val) (fuel : Nat) (j_t : Val) : M Val :=
  body (letS (lit (.str "")) fun _cell => seq (cellInit "bits" _cell *> skip) (seq (setLeft (3000000) *> skip) (seq (letS (pure j_pool) fun _xs => forOfL _xs (fun j_m => tryLimitS (lstmt (exprS (assignE "bits" (addE (cellE "bits") (condE ((pure j_t) >>= fun _c14636_0 => (pure j_m) >>= fun _c14636_1 => callOut (j_decide _c14636_0 _c14636_1)) (lit (.str "1")) (lit (.str "0"))))))) (lseq (lstmt (exprS (assignE "bits" (padEndE (cellE "bits") (getE (pure j_pool) (lit (.str "length"))) (lit (.str "?")))))) (brkS)))) (seq (skip) (ret (cellE "bits"))))))

#print axioms signature

end MDA.SignatureJs
