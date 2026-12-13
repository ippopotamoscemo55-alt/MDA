# MDA Studio · manuale del laboratorio

[Apri con GitHub Codespaces](https://codespaces.new/ippopotamoscemo55-alt/MDA/tree/codex/lean-statement-binding?quickstart=1) · [Scarica il file portatile](MDA-Studio.html)

## Avvio

Su un dispositivo personale usa «Download raw file» nella pagina del file HTML, quindi apri il download con un browser che supporti JavaScript e Web Worker. Non servono Python, Node o chiavi API. Una pagina di anteprima di GitHub mostra il sorgente. In modalità locale conserva la scheda aperta e usa Esporta JSON. La persistenza locale dipende dal browser e dal percorso del file.

Con Codespaces usa il ramo codex/lean-statement-binding e un ambiente aggiornato. In un ambiente preesistente può servire la ricostruzione del contenitore per recepire la configurazione. Il server parte con il contenitore. Per aprirlo usa la porta privata 8765. Se l'avvio automatico fallisce controlla /tmp/mda-studio.log e avvia dalla radice:

```sh
python3 studio/server.py
```

Per l'avvio locale con server usa Python 3.10+ e Node.js 20+ e apri http://127.0.0.1:8765/. Il servizio è per un solo utente, vincolato a loopback. Non rendere pubblica la porta. L'app non usa chiavi API. Verifica le [quote e i costi di Codespaces](https://docs.github.com/en/billing/concepts/product-billing/github-codespaces) prima di creare risorse. Un ambiente spento interrompe i processi. Non eliminare l'ambiente senza avere esportato i dati importanti.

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
