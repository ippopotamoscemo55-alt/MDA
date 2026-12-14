-- Generato da extract.js: non modificare a mano.
-- Sorgente: engine.js, sha256 0287b6d0754f5eb96f923604b772d6f35832d72c22bdf11bc611ce65867ab0e0
import JsLib
namespace MDA.ValidateJs
open MDA.Js

def k_operators : M Val :=
  objE [("@member", lit (.str "sf")), ("@union", lit (.str "f")), ("and", lit (.str "bb")), ("or", lit (.str "bb")), ("imp", lit (.str "bb")), ("iff", lit (.str "bb")), ("not", lit (.str "b")), ("in", lit (.str "ps")), ("eq", lit (.str "pp")), ("sub", lit (.str "ss")), ("disj", lit (.str "ss")), ("same", lit (.str "ss")), ("open", lit (.str "s")), ("closed", lit (.str "s")), ("cl", lit (.str "s")), ("int", lit (.str "s")), ("neg", lit (.str "s")), ("meet", lit (.str "ss")), ("join", lit (.str "ss")), ("sing", lit (.str "p"))]

def k_ret : M Val :=
  objE [("@union", lit (.str "s")), ("cl", lit (.str "s")), ("int", lit (.str "s")), ("neg", lit (.str "s")), ("meet", lit (.str "s")), ("join", lit (.str "s")), ("sing", lit (.str "s"))]

def quant (j_t : Val) : M Val :=
  andE (isArrayE (pure j_t)) (includesE (arrE [lit (.str "all"), lit (.str "ex")]) (getE (pure j_t) (lit (.num 0))))

def visit (j_t : Val) (j_gens : Val) : Nat → Val → Val → Val → M Val
  | 0, _, _, _ => throwE .fuel
  | fuel + 1, j_a, j_ctx, j_d =>
    body (seq (ifS (orE (gtE (incE "n") (lit (.num 180))) (gtE (pure j_d) (lit (.num 32)))) (throwE .fail) (skip)) (seq (ifS (eqE (typeofE (pure j_a)) (lit (.str "string"))) (seq (ifS (notE (mapHasE (pure j_ctx) (pure j_a))) (throwE .fail) (skip)) (ret (mapGetVE (pure j_ctx) (pure j_a)))) (skip)) (letS (pure j_a) fun _arr4156 => letS (nth _arr4156 0) fun j_op => letS (nth _arr4156 1) fun j_x => letS (nth _arr4156 2) fun j_k => letS (nth _arr4156 3) fun j_b => seq (ifS ((pure j_a) >>= fun _c4175_0 => quant _c4175_0) (seq (ifS (orE (orE (orE (orE (orE (gtE (incE "q") (lit (.num 10))) (neE (getE (pure j_a) (lit (.str "length"))) (lit (.num 4)))) (neE (typeofE (pure j_x)) (lit (.str "string")))) (notE (reTestE ((.seq (.bol) (.cls false [(97, 122), (65, 90)]))) (pure j_x)))) (mapHasE (pure j_ctx) (pure j_x))) (notE (includesE (arrE [lit (.str "X"), lit (.str "O"), lit (.str "C"), lit (.str "S"), lit (.str "F")]) (pure j_k)))) (throwE .fail) (skip)) (seq (ifS (neE ((pure j_b) >>= fun _c4423_0 => (mapSetVE (newMapE (some (pure j_ctx))) (pure j_x) (condE (eqE (pure j_k) (lit (.str "X"))) (lit (.str "p")) (condE (eqE (pure j_k) (lit (.str "F"))) (lit (.str "f")) (lit (.str "s"))))) >>= fun _c4423_1 => (addE (pure j_d) (lit (.num 1))) >>= fun _c4423_2 => visit j_t j_gens fuel _c4423_0 _c4423_1 _c4423_2) (lit (.str "b"))) (throwE .fail) (skip)) (ret (lit (.str "b"))))) (skip)) (seq (ifS (mapHasE (pure j_gens) (pure j_op)) (letS (getE (mapGetVE (pure j_gens) (pure j_op)) (lit (.str "sort"))) fun j_typ => seq (ifS (orE (neE (getE (pure j_a) (lit (.str "length"))) (lit (.num 2))) (neE ((pure j_x) >>= fun _c4637_0 => (pure j_ctx) >>= fun _c4637_1 => (addE (pure j_d) (lit (.num 1))) >>= fun _c4637_2 => visit j_t j_gens fuel _c4637_0 _c4637_1 _c4637_2) (pure j_typ))) (throwE .fail) (skip)) (ret (pure j_typ))) (skip)) (seq (ifS (notE (hasOwnE (k_operators) (pure j_op))) (throwE .fail) (skip)) (letS (joinE (mapArrE (sliceE (pure j_a) (lit (.num 1))) (fun j_z => (pure j_z) >>= fun _c4811_0 => (pure j_ctx) >>= fun _c4811_1 => (addE (pure j_d) (lit (.num 1))) >>= fun _c4811_2 => visit j_t j_gens fuel _c4811_0 _c4811_1 _c4811_2)) (lit (.str ""))) fun j_args => seq (ifS (neE (pure j_args) (getE (k_operators) (pure j_op))) (throwE .fail) (skip)) (ret (orE (getE (k_ret) (pure j_op)) (lit (.str "b"))))))))))

def validate (fuel : Nat) (j_t : Val) (j_gens : Val) : M Val :=
  body (letS (condE (isUndefE (pure j_gens)) (newMapE none) (pure j_gens)) fun j_gens => letS (lit (.num 0)) fun _cell => seq (cellInit "n" _cell *> skip) (letS (lit (.num 0)) fun _cell => seq (cellInit "q" _cell *> skip) (seq (ifS (neE ((pure j_t) >>= fun _c5008_0 => (newMapE none) >>= fun _c5008_1 => (lit (.num 0)) >>= fun _c5008_2 => visit j_t j_gens fuel _c5008_0 _c5008_1 _c5008_2) (lit (.str "b"))) (throwE .fail) (skip)) (ret (pure j_t)))))

#print axioms validate

end MDA.ValidateJs
