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

## Campagne autonome da una definizione

Dalla radice inviare un solo oggetto JSON sullo standard input di
`node experiments/autopilot.js`. Per esempio, da una shell POSIX

    echo '{"config":{"root":"T1"},"feedback":true,"leanBudget":10}' | node experiments/autopilot.js

In alternativa a `root` si può usare `source` con una formula chiusa MDA/1.
Il valore predefinito di `cycles` è 3 (da 1 a 8), quello di `width` è 8
(da 2 a 12, genitore incluso), quello di `questions` è 4 per ciclo (da 1 a 10).
`size` limita il catalogo JS da 1 a 3 punti, con valore iniziale 3.
`budget` va da 0 a 300 e conta i nodi logici visitati dalla coda, inizialmente 40.
Non limita il tempo di esecuzione. Il verificatore indipendente può cercare
controesempi fino a tre punti anche quando il catalogo JS è più piccolo.

1. Senza `leanBudget`, la ricerca usa solo JS. Con `until: 1` si arresta dopo il
   primo ciclo. Reinviare la medesima configurazione insieme al campo `checkpoint`
   restituito, omettendo `until`. Il programma ricalcola il prefisso e confronta
   l'impronta. Occorrono la medesima versione e lo stesso ordine delle chiavi.
   La memoria di lavoro resta in RAM e si può disattivare con `reuse: false`.
2. Con `leanBudget` da 1 a 80 si verificano le prime domande dopo la ricerca.
   `direct` distingue gli esiti formali dalla matrice JS. Lean 4.19.0 è richiesto.
3. Con `feedback: true` e `leanBudget`, dopo ogni ciclo si controllano le nuove
   domande in ordine, finché resta capienza. Anche i tentativi infruttuosi contano.
   Gli intervalli [start, end) in `history[].feedback` individuano i controlli in
   `graph.formal.results`. Le variazioni della matrice includono conseguenze indirette.
   Solo `leanQuery` collega una cella a una verifica diretta riuscita. Le due modalità
   formali richiedono un'esecuzione intera.

MDA seleziona il prossimo genitore considerando la variabilità e la diversità
dei profili, il numero di direzioni aperte e la profondità. Fra le domande
preferisce quelle relative al genitore, le mosse dirette, i confronti col verso
opposto già noto, i profili variabili e il guadagno stimato. Gli indici sciolgono
le parità. Le coincidenze finite restano indizi. Il riconoscitore cofinito copre
una parte delle combinazioni booleane di proprietà dei singoletti, discretezza
e T2. Espone soltanto i valori dei due estremi controllati. `unsupported` indica
assenza di una proposta, `unverified` un tentativo non convalidato. Nessuno
dei due equivale a una confutazione. Per riprodurre i controlli mirati

    node --test experiments/test_autopilot.js
    node experiments/check_autopilot.js
    node experiments/check_feedback.js

## Dalle confutazioni alla memoria di una nuova campagna

Dalla radice del progetto, con Node e Lean 4.19.0 disponibili

    node experiments/induction.js > ricerca.json
    node experiments/transfer_study.js < ricerca.json > confronto.json
    node experiments/check_induction.js

Le redirezioni sono per shell POSIX. Il terzo comando è autonomo anche su Windows.
Usa processi distinti per la scoperta, il confronto e la campagna successiva.
Per limitare il primo comando si possono passare gli identificatori delle radici
come argomenti, per esempio `node experiments/induction.js INT_SUB CL_EXT`.

Il motore percorre i nodi delle campagne JS predefinite, estrae leggi universali
su una variabile insiemistica e conserva la successione di mosse. Uniforma il nome
della variabile e ordina i membri delle uguaglianze. Per ogni legge che fallisce
nel catalogo fino a tre punti prova nove sostituzioni simultanee. Per ciascuno
degli operatori interno, chiusura e complemento usa un termine semplice e
l'intersezione o l'unione di due immagini. Le leggi con almeno due varianti
sopravvissute passano al controllo Lean, compresa la confutazione del genitore.
Solo esempi dimostrati universalmente entrano nella generalizzazione sintattica.
Se questa fallisce, il programma cerca restrizioni a insiemi aperti o chiusi.
La minimalità riguarda solo l'ordine di restrizione implementato da repair.js.

Il confronto esclude per identità testuale gli enunciati e le varianti del
campione iniziale e considera anche famiglie che non hanno prodotto regole.
Le nuove sostituzioni contengono complementi e operazioni binarie. Ogni bersaglio
è verificato sia direttamente sia tramite gli esempi conservati. La distinzione
riguarda le procedure di prova e non l'indipendenza matematica dei bersagli.
La memoria non amplia gli assiomi e non importa programmi Lean. Ogni applicazione
passa per una nuova compilazione. Il costo può superare quello del tentativo diretto.

Per riusare i risultati, inserire il solo campo `book` di ricerca.json accanto
a `config`, `feedback: true` e `leanBudget` nella richiesta di autopilot.js.
Il programma usa la memoria sulle conclusioni dei tentativi diretti senza esito.
Il limite conta le domande originali. Le compilazioni di regole e istanze hanno
un costo aggiuntivo. Una cella con `memoryQuery` rimanda al tentativo originale
in `graph.formal.results`. I campi `memory.replay` e `memory.index` individuano
il bersaglio in `graph.formal.replays[replay].targets[index]`. La dipendenza riporta
lo schema, il lotto, il tentativo e l'istanza. Una conseguenza indiretta si
ricostruisce da `path`. Il campo `leanQuery` rimane riservato ai successi diretti.
L'impronta della memoria comprende anche cofinite_proof.js. Ricreare i vecchi
quaderni con memory.js --pack a partire dai gruppi di esempi originali.

## Laboratorio autonomo di topologia

Dalla radice, con Node 24 e Lean 4.19.0 disponibili sul percorso di ricerca,
basta un comando per avviare il pannello e la prima campagna.

    node experiments/desktop.js

Aprire l'indirizzo stampato nel terminale. Il servizio ascolta soltanto su
127.0.0.1 e accetta una campagna alla volta. Il browser invia una configurazione
della grammatica. Il computer genera le formule e le prove. Il pannello permette
di ripetere l'esperimento, modificare le operazioni, studiare tre variabili o
lanciare la ricerca completa. Con --idle attende la scelta, con --full parte
direttamente dalla campagna estesa. Per terminare il servizio usare Ctrl+C.

Per eseguire il ciclo completo una volta, senza servizio HTTP, usare

    node experiments/lab.js --full

Il programma crea una nuova cartella MDA-ricerca-* nella directory corrente.
La cartella contiene index.html, i registri JSON e i lotti di prove con le
dipendenze Lean. L'HTML funziona offline e può avviare altre esplorazioni JS.
Per controllare un'esplorazione esportata usare

    node experiments/lab.js --from MDA-ricerca.json

Si importa soltanto la configurazione iniziale. La verifica può cambiare
l'ordine delle domande, perché le decisioni successive dipendono dai risultati
accettati. L'esperimento con tre variabili si ferma dopo la prima fase.
Per un controllo di coerenza dei riferimenti, degli enunciati e delle impronte

    node experiments/audit_lab.js PERCORSO_DELLA_CARTELLA

L'audit non esegue sorgenti ricevuti dall'esterno. Per ottenere una nuova
verifica occorre rigenerare le prove e farle compilare da Lean.

### Come nascono gli enunciati

1. law_search.js enumera termini a costo limitato generati da interno, chiusura,
   complemento, intersezione e unione. Ogni variabile compare una volta per
   termine. Il costo depth conta le operazioni. Il programma confronta termini
   con le stesse operazioni in posizioni diverse. I profili su due punti
   orientano la priorità e non decidono la validità.
2. autonomy.js chiede le due inclusioni. Una confutazione autorizza la
   restrizione del dominio di una variabile ad aperti o chiusi. Ogni restrizione
   esplorata deve avere tutti i genitori immediati confutati. La minimalità è
   relativa a questo ordine di domini. Per le restrizioni singole si cerca anche
   una sostituzione per dimostrare la necessità. I criteri equivalenti alla
   medesima proprietà possono dare origine a un ponte verificato.
3. concepts.js genera indipendentemente proprietà in una variabile e confronti
   con una seconda variabile. Li accoppia in base a un campione di spazi fino
   a tre punti. Cerca poi la dimostrazione di sufficienza e prova una o due
   sostituzioni simultaneamente per il converso. La lista dei predicati non è
   precostituita. Le prove sono compilate per gli enunciati MDA/1 concreti.
4. concept_order.js confronta le proprietà verificate. Sceglie prima le coppie
   con meno intermedi previsti, chiede a Lean entrambi i versi e distingue gli
   archi stretti dalle equivalenze. La ricerca in ampiezza seleziona un cammino
   minimo per coppia raggiungibile. Ogni corollario viene rigenerato con le
   dimostrazioni dei propri archi e ricompilato con un enunciato autonomo.

La campagna --full usa nove cicli e 110 richieste nella prima fase, dieci cicli
e 40 richieste nella sintesi di proprietà, fino a 48 domande di confronto e
96 cammini di lunghezza fra 2 e 12. I massimali non sono limiti di tempo.
Le ricerche sono deterministiche. L'uguaglianza dei profili può occultare
alternative valide e non autorizza mai a dichiarare un'equivalenza matematica.

### Calcolo modale e limiti

modal.js tratta prefissi universali su S, O, C, premesse globali congiunte
e obiettivi di inclusione, uguaglianza, disgiunzione, apertura o chiusura.
Rappresenta la chiusura tramite la dualità con l'interno. Ogni stato registra
la verità puntuale delle variabili e degli interni distinti. Se un interno è
falso, occorre un successore che conservi gli interni positivi e falsifichi
il corpo. Quando questo successore manca, la ricerca riduce l'intersezione
degli aperti che rende impossibile il caso e propone un lemma di inclusione.
Elimina poi le dipendenze superflue rispetto alle valutazioni considerate.
Quando sopravvive uno stato che viola l'obiettivo, costruisce un preordine
finito e ne controlla la topologia in Lean. Non si presume che sia minimo.

Limiti predefiniti di 13 variabili e interni complessivi, 96 regole nella
saturazione e otto punti per l'esportazione di un controesempio. Esiti limit,
unsupported e unverified restano distinti da lean-refuted. Il browser produce
solo proposte salvo quando mostra un esito archiviato. Il verificatore
compila con Lean 4.19.0 in una directory temporanea, divide i lotti falliti
e accetta soltanto i teoremi attesi con gli assiomi standard ammessi.
Nessun enunciato sulla completezza del codice JavaScript deriva dalla prova
astratta di riduzione finita.

### Riproduzione dei controlli

    node --test experiments/test_modal.js experiments/test_autonomy.js experiments/test_lab.js
    node experiments/check_modal.js
    node experiments/modal_benchmark.js
    python -X utf8 studio/lean/verify_all.py

Il confronto usa le 84 formule generate in modal_benchmark.js. Lo script
modal_benchmark invoca il metodo diretto di partenza. check_modal richiede
anche il controesempio su quattro punti, premesse congiunte, un converso
che usa due sostituzioni, un ponte e il rifiuto di quattro prove alterate.
La suite JS aggiunge un controllo differenziale deterministico su 320 formule.

## Eliminazione di un quantificatore su insiemi

    node experiments/desktop.js --project
    node experiments/projection_lab.js --full
    node experiments/projection_lab.js --audit MDA-ricerca-...
    node experiments/check_projection.js

Il primo comando avvia la campagna breve e il pannello sul solo 127.0.0.1.
Il secondo genera l'archivio esteso senza server. L'audit ricostruisce le
domande e i sorgenti confrontandoli con i file salvati, senza eseguirli.
Per ricompilare da zero usare il secondo comando. L'audit da solo non attesta
l'esecuzione di Lean. Stato del formato MDA-PROJECTION/1.

### Come si sceglie una domanda

Si confrontano inclusioni T(A,B) fra termini con al più tre operazioni.
Identificando due variabili nei termini ternari si generano anche ripetizioni.
Su spazi fino a tre punti si calcola per ogni A se T vale per ogni B.
Si privilegiano profili che richiedono più di una condizione del repertorio
unario, ammettendo solo quelli che riescono su almeno un A proprio non vuoto.
Il repertorio si ricava per confronto fra parole di lunghezza fino a tre
su interno, chiusura e complemento. Si conserva un rappresentante per firma.
La scelta sui campioni perde possibili alternative e non decide la validità.

### Come si impara da un fallimento

Un modello che soddisfa H e viola T esclude tutte le congiunzioni di
condizioni vere in quel modello. La prossima proposta deve violare almeno
una condizione per ciascun modello già visto. Si esplorano congiunzioni
fino a tre fattori. Quando la sufficienza riesce, per ciascuna condizione
si cercano una o due sostituzioni di B che ne implichino la necessità.
Lean ricompila i lemmi nel teorema di equivalenza. Per ogni fattore si
confuta la sufficienza dei rimanenti. Questo dimostra irridondanza nella
forma scelta, senza escludere criteri più brevi. Un tentativo di compilazione
fallito attiva una seconda strategia di analisi per casi fino a otto atomi
locali. Non si cambia la conclusione. I fallimenti residui restano aperti.

### Che cosa significa inesprimibile

Quando il modello soddisfa tutto il repertorio, si tenta di identificare
punti con stessa appartenenza ad A e stessi blocchi raggiungibili. Un
quoziente con al più tre punti è proposto se T vale per ogni B nel quoziente.
Lean controlla la suriettività, le condizioni avanti e indietro sulla
relazione, la controimmagine di A, il fallimento a monte e la validità
a valle per tutti i B. Il teorema sameTable di Projection.lean dimostra
per induzione l'invarianza di tutte le inclusioni fra termini in A di
profondità arbitraria. Il teorema obstruction esclude perfino un predicato
arbitrario della tabella completa di tali inclusioni. La conclusione
riguarda questa rappresentazione e non esclude definizioni con altre
risorse. L'assenza di un quoziente utile non costituisce una prova.

### Campagna di riferimento

Le 60 domande selezionate hanno sette profili campionari. Le 58 equivalenze
si raccolgono in cinque congiunzioni sintatticamente distinte, di cui una
compare 54 volte. Due domande ammettono certificati di inesprimibilità.
I 220 controesempi ausiliari comprendono 116 rimozioni di singole ipotesi.
Le dimensioni dei testimoni sono osservate, senza prova di minimalità.
Nessuna pretesa di originalità bibliografica o di completezza del generatore.

## Coda locale senza interventi fra campagne

Dalla radice del progetto avviare una sola istanza con

    node experiments/continua.js

Il comando richiede Node.js recente e Lean 4.19.0. Non avvia server e non
richiede il browser. Su sistemi che lo consentono abbassa la priorità del
processo. Valuta 15 configurazioni a tre variabili, con al massimo quattro
cicli e 64 richieste per configurazione. Il punteggio conta gli enunciati
previsti ancora privi di esito Lean nell'archivio della coda, dando peso
doppio alle prove previste. Le previsioni non sono risultati matematici.

Esaurite le configurazioni iniziali con punteggio positivo, il motore
riprende dalle coppie non ancora visitate nei registri completati. Passa
da 1.048 coppie a profondità 3 a 42.172 complessive a profondità 4.
Ogni campagna esamina al massimo quattro coppie e 64 richieste. Una coppia
visitata può avere domande irrisolte. La modalità standard si ferma dopo
27 campagne per avvio. Per togliere il limite di campagne eseguire

    node experiments/continua.js --continuo

La modalità continua può occupare il PC per molto tempo e accumulare molti
file. Si ferma a esaurimento delle coppie, in caso di errore oppure quando
il controllo prima di una campagna rileva meno di 1 GiB libero.
Ogni cartella in MDA-ricerca-automatica
contiene un rapporto index.html, il registro e i sorgenti Lean. La presenza
di completata.json indica che la campagna ha terminato l'audit e ha almeno
un esito verificato. Possono restare enunciati aperti.

Premere Ctrl+C per fermarsi. Ripetendo il comando si controllano gli archivi
completati e si riparte dalla scelta della prossima campagna. Una campagna
interrotta si ricalcola da capo. Non si installano servizi in background.
La memoria di questa coda è locale e separata dai rapporti di riferimento.

## Istanze di leggi universali

La coda continua.js usa experiments/results/laboratorio/leggi.json come
repertorio di proposte. Il codice in instances.js riconosce le inclusioni
con un prefisso di quantificatori universali su S e un corpo composto da
variabili, interno, chiusura, complemento, unione e intersezione. Il motore
rigenera in Lean la dimostrazione di partenza e applica ParallelSubst.reuse.
Se il controllo non riesce, tenta la ricerca diretta. Il rapporto HTML
mostra le sostituzioni usate. I file già completati restano invariati.

Riproduzione e limiti in [results/istanze](results/istanze/README.md).
