# MDA Studio · manuale del laboratorio

[File autonomo](MDA-Studio.html) · [Architettura](../docs/ARCHITETTURA_MDA.md)

## Un esperimento da provare

1. Apri **Laboratorio**. La prima formula è quella di Hausdorff. Espandi **Modifica una parte della formula**, seleziona ∀y e poi **Scambia y / U**. Un solo intorno di x deve ora funzionare per tutti gli altri punti. La nuova condizione implica quella di partenza.
2. Applica la mossa. Per confrontarla con la versione iniziale puoi anche usare **Annulla** e **Ripristina**. All’avvio di una ricerca il programma include nella configurazione le ultime 64 mosse consecutive. Se modifichi direttamente il codice, inizia una nuova sequenza.
3. Avvia la ricerca e seleziona il nodo iniziale in **Verifica**. Apri **Confronta con il corpus**. P indica la variante, Q la proprietà scelta. Il primo confronto usa i modelli fino a tre punti. Toccando Q avvii una verifica dedicata fino a quattro punti. Una coincidenza finita può svanire su spazi più grandi o infiniti.
4. Se compare un controesempio, tocca un punto. I punti evidenziati appartengono all’intersezione di tutti gli aperti che lo contengono. Negli spazi finiti questa intersezione è aperta ed è l’intorno minimo.

## Scelte di ricerca

- **Canonica** accorpa rinomine di variabili legate, permutazioni di due argomenti commutativi e doppie negazioni logiche o insiemistiche. Una regola sensibile all’ordine può produrre meno discendenti. **Sintattica** conserva quelle differenze. Gli archivi privi di `reduction` sono ricalcolati in modalità sintattica.
- **Estendi la ricerca alle mosse dell’editor** aggiunge agli scambi e ai cambi di dominio abilitati le variazioni di operatori e sottoinsiemi. Il numero massimo di nodi resta vincolante.
- **Coppie di ipotesi** cerca nel repertorio M9 anche coppie che eliminano insieme i controesempi osservati quando nessuna delle due, da sola, vi riesce. Il suggerimento resta una congettura. Il repertorio è limitato a sei proprietà e ai vincoli di MDA/1.
- L’ordine delle proposte dell’editor privilegia i profili con esempi sia positivi sia negativi, poi il numero di modelli sui quali cambia il risultato. Il denominatore esclude i calcoli incompleti. Il numero di differenze osservate non determina il verso logico della mossa.

## Avvio sul tablet

Scarica il file con **Download raw file** e aprilo in un browser moderno con JavaScript, Web Worker e DecompressionStream. Tieni la pagina aperta durante i calcoli. La persistenza in IndexedDB dipende dal browser e dal percorso. Esporta la rete in JSON prima di aggiornare il file. Per ripristinarla importa la copia e attendi la ripetizione delle ricerche.

- **Rete**. Scegli una radice e aprine i rami. La scheda distingue il testo originale dalle formalizzazioni associate. Se manca una scheda eseguibile, collega una tua formula.
- **Esplorazioni**. Per vedere un ciclo completo scegli «Riproduci la campagna di riferimento» e «Riproduci 19 ricerche». Per una campagna nuova scegli radici e obiettivo. L'opzione M9 può aggiungere una ricerca dopo un controesempio.
- **Registro**. Controlla i ponti incompleti e le quattro prove generali. Dai risultati con controesempio confermato puoi esportare il file Lean.
- **Fonti**. Cerca nel materiale locale oppure invia volontariamente parole chiave a Crossref.

### Server locale facoltativo per sviluppatori

Con Python 3.10+ e Node 20+ avvia `python3 studio/server.py` dalla radice e visita http://127.0.0.1:8765/. Mantieni la porta privata.

## Dalla domanda alla ricerca

1. Il modulo guidato traduce una o due ipotesi e una conclusione in MDA/1. Il pulsante Esplora avvia la ricerca con il confronto indicato e senza ricerca online. Per cambiare i parametri usa Mostra formula.
2. Puoi sostituire la radice con una formula tua. Se l'obiettivo è vuoto, resta fissato alla radice originaria del ciclo. La prima direzione controlla variante ⇒ obiettivo, la seconda il verso opposto. «Distinzioni» conta i nodi con almeno un controesempio in una delle direzioni.
3. Ogni nodo viene esaminato su tutte le classi di omeomorfismo disponibili fino alla cardinalità scelta, incluso il vuoto, salvo limiti espliciti. La domanda è universale sulle strutture, non sui soli spazi non vuoti. Per escludere il vuoto aggiungi alla premessa (ex x X (eq x x)). L'uguaglianza dei profili finiti non è una dimostrazione di equivalenza.
4. Filtra i testimoni o un rappresentante per profilo. Seleziona un nodo e usa Riparti da qui per caricare la sua forma ancora espandibile. Usa come obiettivo carica invece la formula concreta selezionata. Verifica i parametri prima di avviare un nuovo ciclo.
5. Le fonti si consultano a richiesta o a fine ciclo con l'opzione attiva. Invia soltanto termini bibliografici non sensibili. I sei metadati più pertinenti secondo Crossref possono includere ripetizioni o risultati fuori tema. Le ricerche automatiche vengono allegate alla sessione, quelle manuali sono consultazioni temporanee. Un DOI non prova l'enunciato né ne stabilisce l'originalità.

## Linguaggio e ricorsione

Le formule hanno forma prefissa parentetica, con variabili ASCII. I quattro domini X, O, C, S indicano punti, aperti, chiusi e sottoinsiemi. Le costruzioni di base sono all, ex, and, or, not, imp, iff, in, eq, sub, same, disj, open, closed, sing, cl, int, neg, join, meet. La Guida nell'app ne indica le arità. Le variabili non possono essere libere e ogni legame attivo deve usare un nome distinto.

Un nuovo simbolo di tipo S produce espressioni insiemistiche, uno di tipo B produce proposizioni. Un simbolo prende un argomento dello stesso tipo. Inserisci queste due righe in «Nuovi simboli ricorsivi»:

```
gen Apre S = (int (Chiude $a)) | (neg (Apre $a))
gen Chiude S = (cl (Apre $a))
```

Inserisci come radice:

```
(all A S (same (Apre A) A))
```

Il caso base di ogni simbolo è l'identità. A profondità 0 si confronta A con A. Al primo passo si può ottenere int(A) o il complementare di A. Al secondo compare anche int(cl(A)). I simboli vengono conservati nei nodi per continuare la generazione. Le alternative si possono richiamare a vicenda. La semantica dei primitivi resta fissa. Non viene eseguito codice esterno e il motore non inventa autonomamente nuovi primitivi.

Le regole di riscrittura sono separate dalle produzioni. Per esempio:

```
duale: (cl $a) => (neg (int (neg $a)))
rafforza: (or $a $b) => (and $a $b)
```

Si applicano in ogni sottoalbero compatibile e sui risultati delle regole. I segnaposti ripetuti devono corrispondere alla stessa struttura. Nessuna riscrittura è assunta vera a priori. Si scartano gli esiti mal tipati. Sono ammessi al massimo 10 generatori con 8 alternative ciascuno, 12 regole, 180 nodi sintattici, 10 quantificatori e 32 livelli di annidamento. La ricerca procede in ampiezza, con 250 formule al massimo, 10 passi e 5.000 archi memorizzati. La deduplicazione usa la sintassi, non il significato.

## Archiviazione e limiti

Il server esegue un processo Node per ciclo e usa un database separato in ~/.mda-studio/runs.sqlite3. La cronologia visualizza le ultime 100 sessioni. I risultati parziali sono salvati periodicamente. Il processo può continuare chiudendo la scheda mentre il server resta attivo. Un riavvio contrassegna i cicli incompleti come interrotti. La versione portatile usa un Web Worker e tenta di conservare fino a 12 sessioni nello spazio del browser. Il JSON esportato include configurazione, risultati, profili, grafo e riferimenti automatici. L'importazione ricarica soltanto la configurazione e disabilita l'invio online. Ricalcola i risultati usando Avvia esplorazione.

Il limite è di 3 milioni di visite per formula e circa 60 milioni per ciclo. Un punto interrogativo nel profilo indica una valutazione non completata. Il server interrompe la computazione dopo 150 secondi. MDA Studio non modifica database/mda.db e non promuove alcun enunciato a proved. Lean e gli agenti del vecchio progetto non sono collegati a questa interfaccia.

## Riproduzione

```sh
python3 studio/build.py
node --test studio/test_engine.js
python3 -m pytest -q tests/test_mda_studio.py
```

spaces.json è la proiezione degli aperti minimi di mda.topology.finite.spaces_up_to(5, min_n=0). Il test confronta lo snapshot e il file portatile con le sorgenti. Il confronto con il motore Python usa sei proprietà su 186 classi.

## Biblioteca e campagne interrompibili

In **Biblioteca** filtra per area o cerca una parola, per esempio “frontiera”. Apri **Formula ed esempi** per vedere la formula, l’espansione delle abbreviazioni e gli eventuali modelli. **Esplora** crea un nuovo punto di partenza. **Usa come obiettivo** mantiene la definizione già impostata nel laboratorio.

In **Esplorazioni**, scegli le definizioni iniziali e avvia la campagna. **Pausa** ferma il calcolo al prossimo salvataggio. **Riprendi ricerca** continua la prima ricerca incompleta con le impostazioni salvate. Se preferisci fermarti a ogni risultato seleziona **Metti in pausa dopo ogni ricerca**. Rimuovere la coda lascia intatte le ricerche concluse.

La coda è locale al profilo del browser. Prima di cambiare file, browser o dispositivo seleziona **Esporta archivio**. Sul nuovo dispositivo usa **Importa**, attendi il ricalcolo e seleziona **Riprendi ricerca**. Una coda locale già presente ha precedenza su quella importata. Il laboratorio singolo rimane separato dalle campagne.

## Ricoprimenti e basi

Apri **Biblioteca → Quando un ricoprimento è una base?**. All’inizio lo spazio è discreto, con tre punti, e la famiglia contiene soltanto X. La sua unione è X. Non si può ottenere il singoletto {0} come unione di membri di questa famiglia. Seleziona **Usa la base degli intorni minimi** per vedere la differenza. Cambiando topologia cambia anche il criterio concreto che la famiglia deve soddisfare.

Per passare dall’esempio alla ricerca filtra per **Famiglie**. Il dominio F comprende tutte le famiglie di sottoinsiemi. Per esempio, la formula seguente esprime la chiusura degli aperti per unione.

```text
(all B F (imp (all A S (imp (@member A B) (open A))) (open (@union B))))
```

Con tre punti esistono otto sottoinsiemi e 256 famiglie. Il limite di tre punti vale anche quando solo l’obiettivo usa F. Le ricerche con più quantificatori possono produrre profili incompleti se il budget si esaurisce. I risultati sui modelli finiti non consentono di dedurre la compattezza di uno spazio infinito.

## Inizia da un esperimento

All’apertura premi **Cerca un controesempio**. Nel primo esperimento osserva gli aperti dello spazio di due punti. Puoi poi scegliere **Continua dalla variante** per modificarla ancora oppure **Vedi nella rete** per ritrovare la formula precedente. Il laboratorio consente di combinare più mosse e impostare i limiti.

Con **Confronta due proprietà** scegli un’ipotesi e una conclusione. Apri **E nel verso opposto?** per controllare anche la conversa. I risultati sui modelli finiti sono distinti dai commenti matematici preparati per gli esempi. Sotto **Archivio e registro** trovi l’esportazione e l’importazione della rete. Le campagne automatiche sono nella scheda **Campagne**.

### Pausa durante una ricerca

In **Campagne**, il browser salva la prima formula elaborata e in seguito ogni blocco di quattro formule, se restano varianti da studiare. Premi **Pausa**, attendi l’indicazione delle formule salvate e riapri con **Riprendi la campagna** dalla pagina iniziale. Il browser può ripetere il blocco in corso dopo una chiusura improvvisa. Trasferendo il JSON su un altro dispositivo, MDA ricontrolla le formule già elaborate prima di riprendere. Questa funzione è attiva per le campagne.

## Controllo Lean integrato

Con Python 3.10+, Node 20+ e Lean 4.19.0 nel PATH, dalla radice eseguire `python3 studio/server.py` e aprire http://127.0.0.1:8765/ sullo stesso dispositivo. Per un eseguibile Lean esterno al PATH impostare LEAN al suo percorso assoluto. Tenere il servizio locale. Non richiede chiavi API. Nel file HTML autonomo si possono esportare le prove.

In **Inizia** scegliere T₁ e passare dai singoletti chiusi a quelli aperti. Il servizio controlla il controesempio su ℕ. In **Laboratorio** aprire la verifica di una variante. Il controllo automatico riguarda i certificati disponibili nel pannello, separatamente per ogni direzione. La dicitura «Verificato da Lean» si riferisce al teorema indicato. Un esito inconcludente lascia la domanda aperta.

Il servizio accetta solo dati MDA, rigenera il sorgente e confronta le impronte nel browser. Il controllo riguarda un testimone finito tradotto, una tautologia con al massimo nove atomi oppure una confutazione nel frammento cofinito. Quest’ultimo riconosce le forme canoniche T₁, T₂, discrezione, singoletti aperti e combinazioni con not, and, or, imp. Le rinomine arbitrarie non sono ancora riconosciute. Il controllo non equivale a una verifica integrale del compilatore.

## Come leggere un certificato finito

Nel file esportato il teorema MDAWitness.certificate riguarda il modello, i due alberi e il testo canonico di ciascuna formula. Lean controlla che i nomi siano legati e usati con il tipo corretto, che la topologia codificata superi il controllo e che la premessa valga mentre la conclusione fallisce. Invertire il confronto cambia il problema.

[Core.lean](lean/Core.lean) contiene la prova generale per l’interprete finito scritto in Lean. [Extensional.lean](lean/Extensional.lean) ne collega i termini alle condizioni di appartenenza. Questi teoremi non certificano l’intero programma JavaScript. Per confrontare i due interpreti sul corpus eseguire `node studio/lean/core_conformance.js` dalla radice.

## Spazi arbitrari

In **Biblioteca**, cerca BASE_CRITERION, OPEN_UNION o COVER_DEF e apri **Prova generale in Lean**. In **Inizia** puoi anche confrontare T₂ con T₁. Il file scaricato include le definizioni e la prova, compilabile con Lean 4.19.0 senza Mathlib. Sul server locale il controllo si avvia all’apertura del pannello. Questi teoremi valgono anche per spazi infiniti. Il pulsante di esplorazione continua a usare un campione finito.

[General.lean](lean/General.lean) interpreta il linguaggio su spazi arbitrari. [Encoding.lean](lean/Encoding.lean) dimostra l’unicità della rappresentazione finita per sottoinsiemi e famiglie e la corrispondenza dell’unione.

## Dal singolo esempio alla confutazione generale

Nel Laboratorio apri un risultato con un controesempio confermato. Nella verifica scegli **Perché questo esempio confuta la regola generale**. Il pannello permette di scaricare un unico file Lean con la topologia, la premessa, la conclusione e la dimostrazione. Sul server locale il controllo parte all’apertura. Il certificato breve continua a essere disponibile separatamente.

[Transfer.lean](lean/Transfer.lean) dimostra che l’interprete finito Lean e la semantica generale coincidono su ogni modello finito valido e ogni formula chiusa ben tipata. Questo consente di confutare la frase «in ogni spazio, se vale P allora vale Q» trovando un solo spazio con P vera e Q falsa. Se la ricerca non trova un tale spazio, la questione può restare aperta.

## Verificare un valore vero o falso

Nel Laboratorio, conclusa una ricerca, apri una variante oppure la formula iniziale in **Verifica**. Espandi **Controlla la formula su un singolo spazio** e scegli uno spazio. Lo Studio mostra gli aperti e il risultato memorizzato. Con il server locale premi **Verifica con Lean**. Puoi anche scaricare il file autonomo e compilarlo con Lean 4.19.0. Se il risultato è indeterminato non viene generato alcun certificato.

Per esempio, «ogni sottoinsieme è aperto» è vera sullo spazio vuoto e falsa sullo spazio indiscreto di due punti. Puoi controllare entrambe le valutazioni indipendentemente da un confronto con altre formule. La prova riguarda lo spazio scelto. Il modulo [Decision.lean](lean/Decision.lean) specifica cosa viene controllato. [Budget.lean](lean/Budget.lean) descrive come il modello formale contabilizza le visite e distingue l’esaurimento del budget da un esito falso.
