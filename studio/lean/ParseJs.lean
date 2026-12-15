-- Generato da extract.js: non modificare a mano.
-- Sorgente: engine.js, sha256 0287b6d0754f5eb96f923604b772d6f35832d72c22bdf11bc611ce65867ab0e0
import JsLib
namespace MDA.ParseJs
open MDA.Js

def print : Nat → Val → M Val
  | 0, _ => throwE .fuel
  | fuel + 1, j_t =>
    condE (isArrayE (pure j_t)) (addE (addE (lit (.str "(")) (joinE (mapArrE (pure j_t) (fun _m => print fuel _m)) (lit (.str " ")))) (lit (.str ")"))) (pure j_t)

def k_notation : M Val :=
  newMapArrE (arrE [arrE [lit (.str "@ext"), arrE [lit (.num 1), lit (.str "λnotation.0")]], arrE [lit (.str "@boundary"), arrE [lit (.num 1), lit (.str "λnotation.1")]], arrE [lit (.str "@clopen"), arrE [lit (.num 1), lit (.str "λnotation.2")]], arrE [lit (.str "@isolated"), arrE [lit (.num 1), lit (.str "λnotation.3")]], arrE [lit (.str "@adherent"), arrE [lit (.num 2), lit (.str "λnotation.4")]], arrE [lit (.str "@nbd"), arrE [lit (.num 2), lit (.str "λnotation.5")]], arrE [lit (.str "@limit"), arrE [lit (.num 2), lit (.str "λnotation.6")]]])

def callFn (f _xs : Val) : M Val :=
  match f with
  | .str "λnotation.0" => nth _xs 0 >>= fun j_a => arrE [lit (.str "int"), arrE [lit (.str "neg"), pure j_a]]
  | .str "λnotation.1" => nth _xs 0 >>= fun j_a => arrE [lit (.str "meet"), arrE [lit (.str "cl"), pure j_a], arrE [lit (.str "cl"), arrE [lit (.str "neg"), pure j_a]]]
  | .str "λnotation.2" => nth _xs 0 >>= fun j_a => arrE [lit (.str "and"), arrE [lit (.str "open"), pure j_a], arrE [lit (.str "closed"), pure j_a]]
  | .str "λnotation.3" => nth _xs 0 >>= fun j_x => arrE [lit (.str "open"), arrE [lit (.str "sing"), pure j_x]]
  | .str "λnotation.4" => nth _xs 0 >>= fun j_x => nth _xs 1 >>= fun j_a => arrE [lit (.str "in"), pure j_x, arrE [lit (.str "cl"), pure j_a]]
  | .str "λnotation.5" => nth _xs 0 >>= fun j_x => nth _xs 1 >>= fun j_a => arrE [lit (.str "in"), pure j_x, arrE [lit (.str "int"), pure j_a]]
  | .str "λnotation.6" => nth _xs 0 >>= fun j_x => nth _xs 1 >>= fun j_a => arrE [lit (.str "in"), pure j_x, arrE [lit (.str "cl"), arrE [lit (.str "meet"), pure j_a, arrE [lit (.str "neg"), arrE [lit (.str "sing"), pure j_x]]]]]
  | _ => throwE .unsupported

def term (j_ts : Val) (j_s : Val) : Nat → Val → M Val
  | 0, _ => throwE .fuel
  | fuel + 1, j_depth =>
    body (seq (ifS (gtE (pure j_depth) (lit (.num 32))) (throwE .fail) (skip)) (letS (getE (pure j_ts) (postIncE "at")) fun j_tok => seq (ifS (orE (notE (pure j_tok)) (eqE (pure j_tok) (lit (.str ")")))) (throwE .fail) (skip)) (seq (ifS (eqE (pure j_tok) (lit (.str "("))) (scopedS "parts" (arrE []) (seq (whileS (andE (ltE (cellE "at") (getE (pure j_ts) (lit (.str "length")))) (neE (getE (pure j_ts) (cellE "at")) (lit (.str ")")))) (exprS (pushE "parts" ((addE (pure j_depth) (lit (.num 1))) >>= fun _c1364_0 => term j_ts j_s fuel _c1364_0))) fuel) (seq (ifS (orE (neE (getE (pure j_ts) (postIncE "at")) (lit (.str ")"))) (notE (getE (cellE "parts") (lit (.str "length"))))) (throwE .fail) (skip)) (seq (ifS (neE (typeofE (getE (cellE "parts") (lit (.num 0)))) (lit (.str "string"))) (throwE .fail) (skip)) (seq (ifS (mapHasE (k_notation) (getE (cellE "parts") (lit (.num 0)))) (letS (mapGetVE (k_notation) (getE (cellE "parts") (lit (.num 0)))) fun _arr1580 => letS (nth _arr1580 0) fun j_arity => letS (nth _arr1580 1) fun j_expand => seq (ifS (neE (getE (cellE "parts") (lit (.str "length"))) (addE (pure j_arity) (lit (.num 1)))) (throwE .fail) (skip)) (letS (spreadE callFn (pure j_expand) (sliceE (cellE "parts") (lit (.num 1)))) fun j_tree => seq (ifS (gtE (getE ((pure j_tree) >>= fun _c1748_0 => print fuel _c1748_0) (lit (.str "length"))) (lit (.num 2400))) (throwE .fail) (skip)) (ret (pure j_tree)))) (skip)) (ret (cellE "parts"))))))) (skip)) (seq (ifS (orE (orE (eqE (pure j_tok) (lit (.str "@member"))) (eqE (pure j_tok) (lit (.str "@union")))) (mapHasE (k_notation) (pure j_tok))) (ret (pure j_tok)) (skip)) (seq (ifS (notE (reTestE ((.seq (.bol) (.seq ((.rep (.cls false [(36, 36)]) 0 (some 1))) (.seq (.cls false [(97, 122), (65, 90)]) (.seq ((.rep (.cls false [(97, 122), (65, 90), (48, 57), (95, 95)]) 0 (some 30))) (.eol)))))) (pure j_tok))) (throwE .fail) (skip)) (ret (pure j_tok)))))))

def parse (fuel : Nat) (j_s : Val) : M Val :=
  body (seq (ifS (orE (neE (typeofE (pure j_s)) (lit (.str "string"))) (gtE (getE (pure j_s) (lit (.str "length"))) (lit (.num 2400)))) (throwE .fail) (skip)) (letS (orE (reMatchGE ((.alt ((.rep (.cls true [(9, 13), (32, 32), (160, 160), (5760, 5760), (8192, 8202), (8232, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279), (40, 40), (41, 41)]) 1 (none))) (.cls false [(40, 40), (41, 41)]))) (pure j_s)) (arrE [])) fun j_ts => letS (lit (.num 0)) fun _cell => seq (cellInit "at" _cell *> skip) (letS ((lit (.num 0)) >>= fun _c2033_0 => term j_ts j_s fuel _c2033_0) fun j_t => seq (ifS (neE (cellE "at") (getE (pure j_ts) (lit (.str "length")))) (throwE .fail) (skip)) (ret (pure j_t)))))

#print axioms parse

end MDA.ParseJs
