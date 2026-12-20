# Interno, chiusura e complemento

Le composizioni si leggono da destra verso sinistra. I indica l’interno, K la chiusura, N il complemento e Id l’identità. Per esempio IKI applica prima l’interno, poi la chiusura e infine di nuovo l’interno.

## Come il campione corregge la tabella

| Taglia massima | Stati proposti | Transizioni smentite su spazi più grandi |
|---:|---:|---:|
| 0 | 1 | 3 |
| 1 | 2 | 4 |
| 2 | 10 | 4 |
| 3 | 14 | 0 |

La tabella ottenuta su due punti identifica erroneamente IKI e KI. Si consideri lo spazio con punti 0, 1, 2 e aperti ∅, {0}, {1}, {0,1}, X. Per A = {0} si ha KI(A) = {0,2} e IKI(A) = {0}. Il punto 2 appartiene alla chiusura di {0}, ma il suo unico intorno aperto contiene anche 1.

La tabella finale è [generata dal laboratorio](../experiments/operators.js). Lean verifica ogni transizione e dimostra per induzione la riduzione di ogni parola finita in [OperatorTable.lean](../studio/lean/OperatorTable.lean). Le regole matematiche di partenza sono in [OperatorRules.lean](../studio/lean/OperatorRules.lean) e [Discovery.lean](../studio/lean/Discovery.lean). I 91 confronti fra rappresentanti distinti possono usare spazi e sottoinsiemi diversi.

## Diagramma di Hasse

Una freccia da F a G significa che F(A) è contenuto in G(A) per ogni sottoinsieme A di ogni spazio. La relazione è stretta fra operatori, quindi esiste almeno un caso in cui l’inclusione inversa fallisce. Si mostrano soltanto le relazioni di copertura.

```mermaid
flowchart BT
  q0["Id"]
  q1["I"]
  q2["K"]
  q3["N"]
  q4["KI"]
  q5["NI"]
  q6["IK"]
  q7["NK"]
  q8["IKI"]
  q9["NKI"]
  q10["KIK"]
  q11["NIK"]
  q12["NIKI"]
  q13["NKIK"]
  q1 --> q0
  q0 --> q2
  q7 --> q3
  q3 --> q5
  q8 --> q4
  q6 --> q10
  q9 --> q12
  q13 --> q11
  q1 --> q8
  q10 --> q2
  q12 --> q5
  q7 --> q13
  q8 --> q6
  q4 --> q10
  q13 --> q9
  q11 --> q12
```

## Tutti i confronti

Si legge dalla riga alla colonna. Il numero indica il lemma edge corrispondente in [OperatorOrder.lean](../studio/lean/OperatorOrder.lean). Il simbolo × indica un controesempio.

| F ⊆ G | Id | I | K | N | KI | NI | IK | NK | IKI | NKI | KIK | NIK | NIKI | NKIK |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Id | 0 | × | 2 | × | × | × | × | × | × | × | × | × | × | × |
| I | 1 | 3 | 27 | × | 4 | × | 28 | × | 29 | × | 36 | × | × | × |
| K | × | × | 5 | × | × | × | × | × | × | × | × | × | × | × |
| N | × | × | × | 7 | × | 9 | × | × | × | × | × | × | × | × |
| KI | × | × | 26 | × | 10 | × | × | × | × | × | 41 | × | × | × |
| NI | × | × | × | × | × | 12 | × | × | × | × | × | × | × | × |
| IK | × | × | 6 | × | × | × | 14 | × | × | × | 15 | × | × | × |
| NK | × | × | × | 8 | × | 32 | × | 16 | × | 33 | × | 17 | 38 | 37 |
| IKI | × | × | 34 | × | 11 | × | 40 | × | 18 | × | 44 | × | × | × |
| NKI | × | × | × | × | × | 13 | × | × | × | 19 | × | × | 20 | × |
| KIK | × | × | 30 | × | × | × | × | × | × | × | 21 | × | × | × |
| NIK | × | × | × | × | × | 31 | × | × | × | × | × | 22 | 43 | × |
| NIKI | × | × | × | × | × | 35 | × | × | × | × | × | × | 24 | × |
| NKIK | × | × | × | × | × | 39 | × | × | × | 42 | × | 23 | 45 | 25 |

Su 196 coppie ordinate risultano 46 inclusioni, di cui 14 riflessive, e 150 confutazioni. La deduzione usa contrattività, estensività, monotonia, inversione tramite complemento e transitività. La verifica delle inclusioni non usa le valutazioni sui modelli finiti.

Per riprodurre le verifiche dalla radice eseguire `LEAN=lean node experiments/check_operators.js` e `LEAN=lean node experiments/check_order.js`. Per rigenerare questa pagina usare `node experiments/order_report.js`. Si tratta di una ricostruzione del risultato classico di Kuratowski. Il numero di confronti non misura la novità matematica.
