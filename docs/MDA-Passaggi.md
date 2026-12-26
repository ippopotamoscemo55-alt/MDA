# MDA · I tredici passaggi della scoperta matematica

Bilancio del 26 dicembre 2026 sul ramo locale codex/campagne-autonome. Riferimenti interni in MASTER-SPECIFICATION.md §2 e §66 sexies e docs/CHECKLIST_MDA.md. Le indicazioni riguardano il codice verificato su questo ramo. L'integrazione con Studio e la validazione bibliografica sono questioni distinte.

**Priorità.** Consolidare una semantica comune e un calcolo di trasformazioni componibili. La misura del progresso è la capacità di prendere in ingresso una definizione nuova e produrre, senza modifiche al codice, una derivazione controllabile che diventi a sua volta riutilizzabile.

## I passaggi del Master

| N. | Operazione matematica | Capacità osservata | Lavoro ancora necessario |
|---|---|---|---|
| 1 | Acquisire una definizione | MDA/1 rappresenta formule tipate | Rappresentare una teoria con simboli e assiomi dichiarati dall'utente |
| 2 | Analizzare la struttura | Domini, legami e operatori sono espliciti | Tipare funzioni fra portatori differenti e gestire dipendenze fra strutture |
| 3 | Trasformare | Il nuovo calcolo giustifica trasferimenti mediante sostituzioni | Provare la correttezza generale della sostituzione sintattica, inclusa la cattura di variabili |
| 4 | Generare | Le grammatiche producono termini, condizioni e varianti | Lasciare che la teoria di ingresso determini le mosse disponibili |
| 5 | Scartare degenerazioni | Controlli di tipaggio e filtri su modelli | Certificare consistenza delle ipotesi e non banalità oltre il campione |
| 6 | Riconoscere nozioni note | Equivalenze interne verificate in casi selezionati | Allineare definizioni e convenzioni con un corpus esterno documentato |
| 7 | Separare con esempi | Controesempi finiti certificati e coppie di spazi discriminanti | Generare famiglie infinite di modelli e dimostrare la minimalità quando possibile |
| 8 | Stabilire relazioni | Trenta confronti risolti fra sei varianti nella campagna attuale | Estendere indipendenza e incompatibilità a teorie con assiomi diversi |
| 9 | Congetturare | Le ostruzioni guidano la ricerca di un dominio ridotto | Misurare utilità, generalità e ridondanza su domande esterne alla grammatica di sviluppo |
| 10 | Dimostrare o confutare | Lean verifica le prove generate nel frammento coperto | Estendere il calcolo a quantificatori alternati e funzioni |
| 11 | Produrre lemmi e corollari | Le sostituzioni generano obblighi locali ricomposti in prove | Estrarre automaticamente uno schema comune da dimostrazioni già concluse |
| 12 | Memorizzare | Registri, enunciati, sorgenti e dipendenze sono riproducibili | Unificare gli archivi in una rete persistente con invalidazione delle dipendenze |
| 13 | Ripartire da una scoperta | Il criterio ottenuto genera una famiglia successiva in questa campagna | Scegliere in autonomia radici, operazioni e criteri di arresto su problemi estranei alla campagna |

## Che cosa cambia matematicamente

Siano P e Q predicati su spazi di assegnazioni X e Y. Per trasferire una legge universale da P a Q è sufficiente costruire una funzione f da Y a X e dimostrare per ogni y che P(f(y)) implica Q(y). Da un controesempio y a Q si ricava allora il controesempio f(y) a P. Due trasferimenti successivi si compongono. La costruzione vale anche per domini vuoti. Le cinque prove generali di Reindex.lean sono prive di assiomi. Le applicazioni topologiche possono usare gli assiomi standard di Lean.

Questo chiarisce la distinzione tra una trasformazione ben tipata, una deduzione in un solo verso e una vera equivalenza. Per ottenere l'equivalenza si verificano entrambi i versi. Non serve che le due sostituzioni siano inverse.

### Esempio verificato

Sia Q(A,B) la condizione cl(A ∩ B) ⊆ int(A ∪ B). Le due domande originarie sono riportate integralmente nel rapporto. La prima, richiesta per tutti i B, equivale ad A chiuso insieme a Q(A,U) per ogni aperto U. La seconda equivale ad A aperto insieme a Q(A,F) per ogni chiuso F. Per recuperare B arbitrario si scelgono rispettivamente int(B) e cl(B).

Richiedendo la prima legge per ogni A chiuso o la seconda per ogni A aperto si ottiene la stessa proprietà dello spazio. Se E e F sono separati, ossia E ∩ cl(F) e cl(E) ∩ F sono vuoti, allora cl(E) ∩ cl(F) è vuoto.

Per vedere un verso basta scegliere A = cl(E) e U = X ∖ cl(F). Si ha E ⊆ A ∩ U e F ⊆ X ∖ (A ∪ U). Pertanto Q(A,U) rende cl(E) disgiunto da cl(F). Viceversa, per A chiuso e U aperto, E = A ∩ U e F = X ∖ (A ∪ U) sono separati perché cl(E) ⊆ A e cl(F) ⊆ X ∖ U. La disgiunzione delle chiusure dà Q(A,U).

Le quattro classi, dalla più forte alla più debole, richiedono chiusure disgiunte per coppie di insiemi rispettivamente disgiunti, disgiunti dalla chiusura dell'altro in un verso, separati in entrambi i versi, oppure aperti disgiunti. La seconda classe ha anche una formulazione con un solo insieme aperto e disgiunzione ordinaria. I conversi fra classi successive sono falsi. Il rapporto mostra gli aperti dei controesempi.

## Ordine di lavoro e prove di passaggio

1. **P0 e P1 · Semantica e mosse.** Formalizzare in Lean il lemma di sostituzione per termini e formule sotto quantificatori. Verificare che valutare dopo una sostituzione equivalga a valutare con l'assegnazione trasformata. Includere omonimie, domini vuoti, rinomina e sort incompatibili. Il nuovo calcolo semantico rende esplicito l'obiettivo della traduzione.
2. **P2 e P3 · Classificazione e ponti.** Registrare composizioni e controesempi trasportati come derivazioni. Verificare su una nuova famiglia che almeno una domanda venga chiusa richiamando una prova precedente con sostituzione diversa.
3. **P4 · Strutture.** Introdurre due portatori X e Y, funzioni tipate, immagine e controimmagine. Propongo di usare come primo banco di prova la ricerca e la dimostrazione dei criteri equivalenti di continuità via aperti, chiusi e chiusura. Verificare anche la composizione e confutare un converso falso. Successivamente affrontare sottospazi, prodotti e quozienti.
4. **P5 e P6 · Memoria e autonomia.** Confrontare campagne con e senza memoria a uguale budget. Pretendere provenienza ricostruibile e ripresa equivalente dopo un'interruzione. Misurare domande chiuse, famiglie distinte e costo.
5. **P7 e P8 · Letteratura e Studio.** Confrontare definizioni e ipotesi con fonti puntuali e rendere ispezionabili le prove. Nessuna rivendicazione di novità prima di una valutazione indipendente.

Il limite attuale è esplicito. La scelta dei domini aperto e chiuso, il repertorio di predicati e la famiglia di variazioni sono programmati. Il motore seleziona e certifica le istanze. Non inventa ancora liberamente nuovi tipi di strutture.
