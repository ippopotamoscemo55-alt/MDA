'use strict';
const {saturate}=require('./order');
const {refine}=require('./operators');
function render(){
  const {words,arcs,matrix,covers}=saturate(),{history}=refine();
  const labels=words.map(w=>w.toUpperCase()||'Id');
  const lines=[
    '# Interno, chiusura e complemento',
    '',
    'Le composizioni si leggono da destra verso sinistra. I indica l’interno, K la chiusura, N il complemento e Id l’identità. Per esempio IKI applica prima l’interno, poi la chiusura e infine di nuovo l’interno.',
    '',
    '## Come il campione corregge la tabella',
    '',
    '| Taglia massima | Stati proposti | Transizioni smentite su spazi più grandi |',
    '|---:|---:|---:|',
    ...history.map(h=>'| '+h.size+' | '+h.states+' | '+h.failures.length+' |'),
    '',
    'La tabella ottenuta su due punti identifica erroneamente IKI e KI. Si consideri lo spazio con punti 0, 1, 2 e aperti ∅, {0}, {1}, {0,1}, X. Per A = {0} si ha KI(A) = {0,2} e IKI(A) = {0}. Il punto 2 appartiene alla chiusura di {0}, ma il suo unico intorno aperto contiene anche 1.',
    '',
    'La tabella finale è [generata dal laboratorio](../experiments/operators.js). Lean verifica ogni transizione e dimostra per induzione la riduzione di ogni parola finita in [OperatorTable.lean](../studio/lean/OperatorTable.lean). Le regole matematiche di partenza sono in [OperatorRules.lean](../studio/lean/OperatorRules.lean) e [Discovery.lean](../studio/lean/Discovery.lean). I 91 confronti fra rappresentanti distinti possono usare spazi e sottoinsiemi diversi.',
    '',
    '## Diagramma di Hasse',
    '',
    'Una freccia da F a G significa che F(A) è contenuto in G(A) per ogni sottoinsieme A di ogni spazio. La relazione è stretta fra operatori, quindi esiste almeno un caso in cui l’inclusione inversa fallisce. Si mostrano soltanto le relazioni di copertura.',
    '',
    '```mermaid','flowchart BT',
    ...labels.map((s,i)=>'  q'+i+'["'+s+'"]'),
    ...covers.map(({a,b})=>'  q'+a+' --> q'+b),
    '```','',
    '## Tutti i confronti','',
    'Si legge dalla riga alla colonna. Il numero indica il lemma edge corrispondente in [OperatorOrder.lean](../studio/lean/OperatorOrder.lean). Il simbolo × indica un controesempio.',
    '',
    '| F ⊆ G | '+labels.join(' | ')+' |',
    '|---|'+labels.map(()=>'---:|').join(''),
    ...matrix.map((row,i)=>'| '+labels[i]+' | '+row.map(v=>v??'×').join(' | ')+' |'),
    '',
    'Su '+words.length**2+' coppie ordinate risultano '+arcs.length+' inclusioni, di cui '+words.length+' riflessive, e '+(words.length**2-arcs.length)+' confutazioni. La deduzione usa contrattività, estensività, monotonia, inversione tramite complemento e transitività. La verifica delle inclusioni non usa le valutazioni sui modelli finiti.',
    '',
    'Per riprodurre le verifiche dalla radice eseguire `LEAN=lean node experiments/check_operators.js` e `LEAN=lean node experiments/check_order.js`. Per rigenerare questa pagina usare `node experiments/order_report.js`. Si tratta di una ricostruzione del risultato classico di Kuratowski. Il numero di confronti non misura la novità matematica.',
    ''
  ];
  return lines.join('\n');
}
module.exports=render;
if(require.main===module)process.stdout.write(render());
