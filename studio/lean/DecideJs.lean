-- Generato da extract.js: non modificare a mano.
-- Sorgente: engine.js, sha256 0287b6d0754f5eb96f923604b772d6f35832d72c22bdf11bc611ce65867ab0e0
import JsLib
namespace MDA.DecideJs
open MDA.Js

def quant (j_t : Val) : M Val :=
  andE (isArrayE (pure j_t)) (includesE (arrE [lit (.str "all"), lit (.str "ex")]) (getE (pure j_t) (lit (.num 0))))

def ev_for1 (rec_ev : Val → M Val) (j_x : Val) (j_z : Val) (j_all : Val) (j_v : Val) : Stmt :=
  seq (exprS (mapSetE (pure j_x) (pure j_v))) (ifS (neE ((pure j_z) >>= fun _c12320_0 => rec_ev _c12320_0) (pure j_all)) (ret (notE (pure j_all))) (skip))

def ev (j_tree : Val) (j_s : Val) : Nat → Val → M Val
  | 0, _ => throwE .fuel
  | fuel + 1, j_a =>
    body (seq (ifS (ltE (decLeftE) (lit (.num 0))) (throwE .limit) (skip)) (seq (ifS (eqE (typeofE (pure j_a)) (lit (.str "string"))) (ret (mapGetE (pure j_a))) (skip)) (letS (pure j_a) fun _arr12194 => letS (nth _arr12194 0) fun j_op => letS (nth _arr12194 1) fun j_x => letS (nth _arr12194 2) fun j_y => letS (nth _arr12194 3) fun j_z => seq (ifS ((pure j_a) >>= fun _c12213_0 => quant _c12213_0) (seq (ifS (andE (eqE (pure j_y) (lit (.str "F"))) (notE (getE (pure j_s) (lit (.str "F"))))) (throwE .limit) (skip)) (letS (eqE (pure j_op) (lit (.str "all"))) fun j_all => seq (letS (getE (pure j_s) (pure j_y)) fun _xs => forOf _xs (ev_for1 (ev j_tree j_s fuel) j_x j_z j_all)) (ret (pure j_all)))) (skip)) (letS ((pure j_x) >>= fun _c12374_0 => ev j_tree j_s fuel _c12374_0) fun j_u => switchS (pure j_op) [(lit (.str "@union"), ret (getE (getE (pure j_s) (lit (.str "unions"))) (pure j_u))),
    (lit (.str "@member"), ret (boolE (binE band ((pure j_y) >>= fun _c12465_0 => ev j_tree j_s fuel _c12465_0) (binE shl (lit (.num 1)) (pure j_u))))),
    (lit (.str "and"), ret (andE (pure j_u) ((pure j_y) >>= fun _c12504_0 => ev j_tree j_s fuel _c12504_0))),
    (lit (.str "or"), ret (orE (pure j_u) ((pure j_y) >>= fun _c12530_0 => ev j_tree j_s fuel _c12530_0))),
    (lit (.str "imp"), ret (orE (notE (pure j_u)) ((pure j_y) >>= fun _c12558_0 => ev j_tree j_s fuel _c12558_0))),
    (lit (.str "not"), ret (notE (pure j_u))),
    (lit (.str "iff"), skip),
    (lit (.str "eq"), skip),
    (lit (.str "same"), ret (eqE (pure j_u) ((pure j_y) >>= fun _c12633_0 => ev j_tree j_s fuel _c12633_0))),
    (lit (.str "in"), ret (boolE (binE band (binE shl (lit (.num 1)) (pure j_u)) ((pure j_y) >>= fun _c12675_0 => ev j_tree j_s fuel _c12675_0)))),
    (lit (.str "sub"), ret (eqE (binE band (pure j_u) (unE bnot ((pure j_y) >>= fun _c12704_0 => ev j_tree j_s fuel _c12704_0))) (lit (.num 0)))),
    (lit (.str "disj"), ret (eqE (binE band (pure j_u) ((pure j_y) >>= fun _c12741_0 => ev j_tree j_s fuel _c12741_0)) (lit (.num 0)))),
    (lit (.str "cl"), ret (binE bxor (getE (pure j_s) (lit (.str "full"))) (getE (getE (pure j_s) (lit (.str "interior"))) (binE bxor (getE (pure j_s) (lit (.str "full"))) (pure j_u))))),
    (lit (.str "int"), ret (getE (getE (pure j_s) (lit (.str "interior"))) (pure j_u))),
    (lit (.str "neg"), ret (binE bxor (getE (pure j_s) (lit (.str "full"))) (pure j_u))),
    (lit (.str "sing"), ret (binE shl (lit (.num 1)) (pure j_u))),
    (lit (.str "meet"), ret (binE band (pure j_u) ((pure j_y) >>= fun _c12909_0 => ev j_tree j_s fuel _c12909_0))),
    (lit (.str "join"), ret (binE bor (pure j_u) ((pure j_y) >>= fun _c12936_0 => ev j_tree j_s fuel _c12936_0))),
    (lit (.str "open"), ret (eqE (getE (getE (pure j_s) (lit (.str "interior"))) (pure j_u)) (pure j_u))),
    (lit (.str "closed"), ret (eqE (getE (getE (pure j_s) (lit (.str "interior"))) (binE bxor (getE (pure j_s) (lit (.str "full"))) (pure j_u))) (binE bxor (getE (pure j_s) (lit (.str "full"))) (pure j_u))))] (throwE .fail)))))

def decide (fuel : Nat) (j_tree : Val) (j_s : Val) : M Val :=
  body (seq (resetEnv *> skip) (ret ((pure j_tree) >>= fun _c13096_0 => ev j_tree j_s fuel _c13096_0)))

#print axioms decide

end MDA.DecideJs
