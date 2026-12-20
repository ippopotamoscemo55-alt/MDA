# Laboratorio di scoperta MDA

Questi comandi si eseguono dalla radice del ramo di sviluppo con Node 24 e Lean 4.19.0. Si può impostare LEAN al percorso dell'eseguibile. Il laboratorio usa i sorgenti locali del progetto e non richiede API. Il tempo dipende dal numero di formule e dalle risorse disponibili.

## Prima prova

    node experiments/abstract.js < experiments/refine_example.json

Due esempi hanno la forma int(T) = T. L'anti-unificazione sostituisce termini differenti con uno stesso parametro quando ricorrono nelle stesse posizioni. Il risultato iniziale int(A) = A per A arbitrario è falso. Il rapporto mostra il controesempio, la ricerca di un dominio più restrittivo e le applicazioni della versione corretta.

- initial contiene il primo tentativo. Un controesempio è una confutazione della generalizzazione.
- repairs esplora i domini S (parti arbitrarie), O (aperti) e C (chiusi). Si considerano al più quattro quantificatori universali su S nel prefisso.
- alternatives considera solo restrizioni minime certificate. accepted richiede la copertura di tutti gli esempi iniziali. In generalization contano solo gli indici in verifiedInstances, numerati da uno nell'ordine degli esempi iniziali seguito dagli esempi riservati.
- Un campo missing indica quale condizione di applicazione non è stata dimostrata.

La selezione delle restrizioni usa solo training. Il test heldOut controlla il riuso e può includere esempi negativi. I casi dimostrativi sono costruiti a mano e le identità di base sono note al motore.

## Altri esperimenti

| Comando | Risultato |
|---|---|
| `node experiments/verify_all.js` | Test JS, controlli delle prove, riparazioni, rete, memoria e audit |
| `node experiments/repair.js < experiments/repair_example.json` | Restrizioni minime dei domini e testimoni dei loro indebolimenti |
| `node experiments/bridge.js` | Confronto di 384 formule con COVER_ONE e verifica delle due direzioni |
| `node experiments/corpus_audit.js` | Formule canoniche, risultati, testimoni, impronte e assiomi |
| `node experiments/audit_report.js` | Tabella Markdown dell'universalità |
| `node experiments/network.js < experiments/network_example.json` | Esplorazione JS, anche senza Lean |
| `python studio/lean/verify_all.py` | Verifiche storiche, estrazione e conformità JS. Richiede anche Acorn |

## Memoria fra processi

Esempio con due processi distinti in una shell POSIX.

    node -e "console.log(JSON.stringify([require('./experiments/refine_example.json').training]))" | node experiments/memory.js --pack > notebook.json
    node -e "console.log(JSON.stringify({book:require('./notebook.json'),targets:require('./experiments/refine_example.json').heldOut}))" | node experiments/memory.js

La memoria conserva esempi canonici e schemi. Il processo successivo rigenera le prove con la semantica corrente. Se le impronte cambiano, ricostruire il quaderno dagli esempi originali e ripetere la verifica. L'impronta rileva modifiche accidentali e non autentica un file esterno. Il risparmio di compilazioni vale solo per chiavi identiche all'interno di una stessa sessione di verifica.

## Rete verificata

Passare questo esempio a `node experiments/network.js --lean` su stdin.

```json
{"campaigns":[{"formulas":["(all x X (all y X (eq x y)))","(all U O (closed U))"],"queries":[[0,1],[1,0]],"budget":10,"leanBudget":2}]}
```

Gli indici della rete partono da zero. budget conta i sottoproblemi JS. leanBudget controlla il numero di richieste esplicite, senza limitare il tempo totale delle compilazioni. Per certificare un'esplorazione automatica passare formulas e queries risultanti senza rounds. Nella matrice, leanQuery punta al controllo diretto in formal.results. Ricontrollare separatamente una deduzione transitiva prima di presentarla come verificata da Lean.

## Interpretazione

lean-verified richiede compilazione e controllo degli assiomi. Se universal è vero, Lean dimostra la conclusione indipendentemente dalla premessa. lean-refuted indica una confutazione verificata dell'implicazione. unsupported, unverified e open lasciano il problema aperto. Nessuno di questi stati stabilisce originalità bibliografica.

I file sono pensati per uso locale su un repository fidato. Non eseguire prove Lean provenienti da un client. Gli ingressi dell'utente sono formule MDA/1. Gli script di prova sono prodotti dal generatore locale.

## Conservare le prove e ripetere i controlli

Con `node experiments/corpus_audit.js --sources` la sezione report.sources associa ciascuna impronta al lotto Lean esatto. Ogni risultato individua il lotto con batch e il teorema con index. Anche `node experiments/verify_discovery.js --sources` espone i sorgenti dei lotti accettati. L'opzione aumenta l'output, senza modificare la selezione delle prove. Il formato di ingresso continua ad ammettere solo domande matematiche.

Per separare le due fasi del controllo storico usare `python studio/lean/verify_all.py --phase proofs` e `python studio/lean/verify_all.py --phase conformance`. La seconda ricompila le dipendenze dei confronti e controlla i sette sorgenti estratti. Da sola non controlla tutti i teoremi. Senza opzioni si eseguono entrambe le fasi.

## Composizioni di interno, chiusura e complemento

    node experiments/operators.js
    node experiments/operators.js --lean
    LEAN=lean node experiments/check_operators.js

Le lettere i, k, n indicano interno, chiusura e complemento. La stringa vuota rappresenta l'identità. In iki l'operatore a sinistra si applica per ultimo.

Il primo comando restituisce history, con le transizioni smentite e le taglie dei modelli, e candidate, con la tabella proposta. Il secondo produce il sorgente di OperatorTable.lean. La prova per induzione richiede che ogni transizione conservi la semantica. Se una delle uguaglianze non è dimostrabile dalle regole disponibili, la proposta resta da verificare. Il terzo comando confronta il sorgente salvato, compila il modulo, verifica gli errori intermedi e separa le coppie di rappresentanti mediante controesempi Lean.

La distinzione riguarda operazioni considerate su tutti gli spazi e su tutti i sottoinsiemi. Le prove possono usare testimoni differenti. Non è stato cercato un singolo sottoinsieme sul quale i 14 risultati siano simultaneamente distinti.

## Ordine fra operatori

    node experiments/order.js
    node experiments/order.js --lean
    LEAN=lean node experiments/check_order.js

Il primo comando restituisce le inclusioni dedotte e le dipendenze di ciascun arco. Una cella nulla significa solo che la ricerca deduttiva non ha trovato una prova. Il terzo comando richiede un controesempio Lean per ciascuna cella nulla e una prova Lean negli altri casi. In questo esperimento tutte le coppie sono decise. La [matrice con il diagramma di Hasse](../docs/ORDINE_OPERATORI.md) è generata da order_report.js.

## Verifica diretta della rete di esempio

    LEAN=lean node experiments/check_network.js

Il controllo ricostruisce le 30 direzioni della rete a sei formule senza utilizzare le sue risposte come premesse. Le formule quantificate possono diventare atomi proposizionali opachi. Se la tavola di verità suggerisce una deduzione, Lean verifica la regola per proposizioni arbitrarie e controlla la sua applicazione agli enunciati concreti. Il confronto con la rete JS avviene soltanto dopo le verifiche.
