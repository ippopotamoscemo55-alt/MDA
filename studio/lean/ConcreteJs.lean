-- Generato da extract.js: non modificare a mano.
-- Sorgente: engine.js, sha256 0287b6d0754f5eb96f923604b772d6f35832d72c22bdf11bc611ce65867ab0e0
import JsLib
namespace MDA.ConcreteJs
open MDA.Js

def quant (j_t : Val) : M Val :=
  andE (isArrayE (pure j_t)) (includesE (arrE [lit (.str "all"), lit (.str "ex")]) (getE (pure j_t) (lit (.num 0))))

def concrete  : Nat → Val → Val → M Val
  | 0, _, _ => throwE .fuel
  | fuel + 1, j_t, j_gens =>
    body (seq (ifS (notE (isArrayE (pure j_t))) (ret (pure j_t)) (skip)) (seq (ifS (mapHasE (pure j_gens) (getE (pure j_t) (lit (.num 0)))) (ret ((getE (pure j_t) (lit (.num 1))) >>= fun _c3784_0 => (pure j_gens) >>= fun _c3784_1 => concrete  fuel _c3784_0 _c3784_1)) (skip)) (seq (ifS ((pure j_t) >>= fun _c3809_0 => quant _c3809_0) (ret (catE [(true, slice2E (pure j_t) (lit (.num 0)) (lit (.num 3))), (false, (getE (pure j_t) (lit (.num 3))) >>= fun _c3842_0 => (pure j_gens) >>= fun _c3842_1 => concrete  fuel _c3842_0 _c3842_1)])) (skip)) (ret (catE [(false, getE (pure j_t) (lit (.num 0))), (true, mapArrE (sliceE (pure j_t) (lit (.num 1))) (fun j_v => (pure j_v) >>= fun _c3899_0 => (pure j_gens) >>= fun _c3899_1 => concrete  fuel _c3899_0 _c3899_1))])))))

#print axioms concrete

end MDA.ConcreteJs
