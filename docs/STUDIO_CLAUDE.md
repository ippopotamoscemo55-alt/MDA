## Aggiornamento del 24 dicembre 2026 · SQLite

Per il §67 eseguire `python -X utf8 studio/check_sqlite_close.py` prima di `python -X utf8 studio/check_local_lean.py`. Il primo ha confermato su Linux la chiusura dopo commit e rollback. Sul Lenovo occorre confermare che il test integrato termini con codice zero dopo la rimozione del database temporaneo.

## §66 decies · Riuso di leggi sotto quantificatori

Quando il termine sostitutivo contiene un nome già legato nel corpo,
la sostituzione diretta può cambiarne il significato. In Lean 4.19,
`Alpha.invariant` dimostra nei due versi la conservazione di
`General.satisfies` per ogni rinomina iniettiva uniforme, su portatori
arbitrari, anche vuoti o infiniti. Per formule aperte occorre trasportare
l'assegnazione e il contesto, come precisano `formulas` e `formulaOk`.

`Alpha.applyLaw` rinomina il corpo e le chiavi della sostituzione,
lasciando intatti i termini del contesto di arrivo. Il prefisso contiene
una Z in più della lunghezza massima dei nomi riservati. `vacant` prova
che i nomi prodotti sono liberi nel contesto. `sound` trasferisce una
legge dimostrata se il controllo di `ParallelSubst` accetta il risultato.
L'implicazione inversa per la specializzazione non è garantita.

In `experiments/alpha.js`, `specialize('(all A S (ex B S (same A B)))',
[['B','S']], ['B'])` produce `(all B S (ex ZZB S (same B ZZB)))` e
il certificato condizionale Lean. Le sostituzioni riguardano il prefisso
universale S, mentre i quantificatori interni possono avere tutte e cinque
le sorte. La scelta dei termini resta al chiamante. Il generatore non
modifica la coda delle campagne e non classifica la premessa come provata.

Controlli eseguiti su Linux a partire da e1f0959. Compilati da zero Core,
Separation, Cofinite, General, Substitution, ParallelSubst e Alpha con
`lean -j1`. Con LEAN_PATH sulla directory degli olean e MDA_ALPHA_LEAN
sull'eseguibile Lean, `node --test studio/test_*.js experiments/test_*.js`
ha superato 123 test. Cinque trasferimenti accettati e un riferimento
alterato respinto. Integrati modulo e test in `studio/lean/verify_all.py`,
senza rieseguire l'intera verifica. Resta da automatizzare la scelta
delle istanze quantificate nelle campagne.

## §66 novies · Prosecuzione oltre la prima coda

Dopo le quindici configurazioni iniziali, la coda seleziona le coppie
non ancora visitate nei registri completati e passa dalla profondità 3
alla 4. Il comando `node experiments/continua.js --continuo` rimuove il
limite di 27 campagne per avvio. Restano i limiti per campagna, di
grammatica e di spazio su disco. Gli archivi precedenti rimangono validi.
Controlli in experiments/test_continua.js e prova di ripresa con Lean.
Visitare una coppia non equivale a risolverne tutte le restrizioni.

## §66 octies · Sostituzione simultanea e riuso in campagna

ParallelSubst.lean formalizza la sostituzione simultanea di regioni,
la località rispetto alle assegnazioni, la composizione e il riuso di una
premessa chiusa. Il controllo richiede sorgente e risultato ben tipati e
respinge i conflitti di nomi. La composizione sintattica non autorizza a
saltare i controlli di freschezza. Manca ancora la rinomina preventiva.

La coda continua.js cerca corrispondenze con inclusioni universali del
laboratorio. Ogni premessa è ricompilata. Il test
`node experiments/check_instances.js --archive` verifica 4 domande della
coda e 24 istanze costruite, 8 delle quali oltre il limite modale diretto.
Tre mutazioni sono rifiutate. Una campagna ternaria di 64 domande ha
riusato 3 leggi istanziate nelle 10 prove accettate, con 54 confutazioni.
Dettagli in experiments/results/istanze/README.md. Il riconoscimento JS è
più ristretto del teorema Lean e non copre tutte le formule MDA/1.

## §66 septies · Sostituzione controllata e coda locale

Substitution.lean dimostra che sostituire un termine di insieme a una
variabile libera S conserva i tipi e coincide semanticamente con la modifica
dell'assegnazione. Si usa il vincolo di freschezza di Formula.ok, anche sotto
quantificatori universali ed esistenziali su X, S, O, C e F. Il controllo
checked respinge conflitti di nomi e sort errati. Resta da automatizzare la
rinomina preventiva e la sostituzione simultanea. L'integrazione del lemma
nel generatore JS rimane aperta.

Il comando `node experiments/continua.js` seleziona campagne ternarie con
punteggio positivo e salva una marca di completamento dopo l'audit.
Ripresa per campagna e limiti in experiments/README.md. Prove riproducibili
con Lean 4.19.0 su Substitution dopo General e con
`node --test experiments/test_continua.js`. Nessun servizio residente.

## §66 sexies · Trasferimento fra leggi e nuove radici

Reindex.lean formalizza riduzioni semantiche, composizione e trasporto
dei controesempi su domini arbitrari. La regola pair è usata nelle prove
generate da experiments/extension.js e modal_lean.js. Il lemma sintattico
generale sotto quantificatori resta aperto. Vedere docs/MDA-Passaggi.md.

Eseguire `node experiments/extension_lab.js` oppure `node experiments/desktop.js --extend`.
La campagna ricostruisce le due ostruzioni, seleziona domini ridotti per B,
dimostra due equivalenze locali e quattro fra proprietà di spazi. La radice
sugli insiemi separati genera sei varianti e 30 confronti, con 18 prove
e 12 controesempi verificati. Le firme sui 47 modelli di taglia fino a
quattro non decidono le equivalenze. La grammatica e il tipo di variazioni
sono fissati. La verifica riguarda la campagna selezionata e non prova
completezza, originalità, né equivalenza globale JS-Lean.
`node experiments/extension_lab.js --audit CARTELLA` rigenera i sorgenti
senza eseguirli. Controlli con `node --test experiments/test_extension.js`
e `node experiments/check_extension.js` inclusi tre casi alterati.
Nessuna modifica alla pagina principale di Studio.

## Eliminazione di B e limiti espressivi · §66 quinquies

La modalità `node experiments/desktop.js --project` chiede quando una
inclusione per ogni B ammetta un criterio su A. Il motore genera termini
anche con variabili ripetute, scarta congiunzioni tramite controesempi,
sintetizza sostituzioni per dedurre ogni ipotesi e verifica le rimozioni.
Se un modello sfugge all'intero repertorio, prova a costruire un quoziente
che distingua la domanda pur conservando tutte le inclusioni unarie.
Projection.lean dimostra la conservazione per termini di profondità
arbitraria su preordini. Lo stato lean-inexpressible certifica il limite di
quel linguaggio e resta distinto sia da lean-refuted sia da un caso aperto.

Con `node experiments/projection_lab.js --full`, la campagna di riferimento
copre 60 domande. Lean ha verificato 58 equivalenze in cinque forme di
condizione, 220 confutazioni ausiliarie e due ostruzioni. Due prove hanno
richiesto un secondo tentativo per casi. La ricerca è limitata e le verifiche
di originalità rimangono aperte. Riproduzione e limiti in experiments/README.md.
Controlli mirati con `node --test experiments/test_projection.js` e
`node experiments/check_projection.js`, compresi tre controlli negativi.
Il rapporto permette di variare B nei due spazi. Studio rimane invariato.

## Laboratorio autonomo · §66 quater

Da una grammatica di operazioni su insiemi, MDA propone inclusioni nei due
versi. Le confutazioni guidano la restrizione delle ipotesi e le prove
guidano la ricerca di caratterizzazioni, sostituzioni per il converso,
ponti e corollari. Ogni cammino selezionato viene ricompilato in Lean.
Le firme su campioni finiti stabiliscono priorità. Soltanto una prova
verificata o un controesempio verificato chiude una domanda.

Modal, Filtration e FiniteLaw formalizzano la riduzione finita per il
frammento universale con domini S/O/C e matrice booleana senza quantificatori.
La dimostrazione copre anche portatori vuoti e infiniti. Il codice JS ha
limiti ulteriori, descritti in experiments/README.md. Nessuna garanzia di
completezza del programma o novità bibliografica. Nella campagna estesa,
139 prove e 85 confutazioni su 224 enunciati distinti, inclusi 45 corollari.
Nel confronto separato su 84 enunciati i casi irrisolti scendono da 39 a zero.

Dalla radice si avvia il pannello locale con `node experiments/desktop.js`
oppure una singola ricerca estesa con `node experiments/lab.js --full`.
L'HTML autonomo esplora e visualizza, mentre la certificazione richiede Lean
4.19.0. Controlli con `node experiments/check_modal.js` e
`python -X utf8 studio/lean/verify_all.py`. L'interfaccia di Studio rimane invariata.

## Memoria fra campagne · §66 ter

Vedi experiments/README.md e check_induction.js. Su 58 bersagli si contano 14 prove comuni, tre aggiunte dalla memoria e 41 confutazioni. Controllati i tre passaggi in processi separati e 94 test JS. Il campo book contiene esempi e schemi ancora privi di ipotesi. Accettare solo istanze ricompilate. Il riferimento memoryQuery documenta la prova della conclusione, mentre leanQuery rimane riservato al controllo diretto. Ricreare i vecchi quaderni dopo l'estensione dell'impronta. Nessuna modifica ai moduli Lean o all'interfaccia di Studio.

## Campagne autonome · 25 dicembre 2026

Vedi §66 bis e experiments/README.md. La modalità feedback di autopilot.js ricontrolla localmente le domande fra cicli. Su tre radici la sequenza cambia in tutti e tre i casi, con 12 prove e otto confutazioni su 30 tentativi. I 91 test JS e i due controlli Lean mirati sono passati. Il modello cofinite-N prodotto da counterproof.js espone solo la coppia verificata, senza maschera simbolica. Conservare questa distinzione nell'integrazione in Studio. Nessuna modifica al verificatore storico o ai moduli Lean esistenti.

# Claude · Consegna del 20 dicembre 2026

Riparti dal ramo codex/lean-statement-binding, che integra e3db207 e il §56 (adc6b0444). Confrontalo col tuo ramo prima di intervenire. Mantieni i tuoi commit separati. Codex segue l'automazione delle prove su insiemi, interno e chiusura, il riuso e la verifica delle campagne. Lascia a Codex Discovery.lean e gli esperimenti JS.

1. Chiudi il divario fra encSM ed encS. Costruisci un'unica rappresentazione del modello che giustifichi sia la firma sia il testimone. Controlla che l'indice selezioni proprio il modello valutato anche con duplicati e ordine inverso. Se le due codifiche hanno campi diversi, dimostra un lemma di proiezione sui campi letti, evitando di postularne l'uguaglianza.
2. Dimostra grammar_gensOk dalla grammatica accettata. Registra le precondizioni su limiti e terminazione. Se manca un collegamento, isola il primo lemma ancora aperto con firma e caso di prova minimo.
3. Prosegui con la certificazione dei cammini del §55. Tratta gli archi cardinality come ipotesi esplicite finché non sarà verificata la completezza del §56. Un controllo finito isolato non autorizza una prova universale.

Per ogni tappa aggiorna docs/PASSAGGIO_CODEX.md con commit, teoremi, assiomi, test negativi ed esito effettivo di python studio/lean/verify_all.py. Verifica che il lavoro non duplichi risultati già disponibili e segnala eventuali cambiamenti di contratto. Nessuna modifica a master.

## Avanzamento Codex §58

Discovery.lean e gli esperimenti discover, verify_discovery e check_discovery sono di competenza Codex. Il controllo locale ha verificato 22 enunciati, cinque implicazioni e 30 variazioni. Per i cammini tieni distinte prove universali, implicazioni con premessa, esiti puramente JS e casi ancora aperti. Il rapporto JSON non è un certificato autonomo. Rigenerare e ricompilare la prova.

## Avanzamento Codex §§59–61

Per la verifica della rete, matrix[i][j].leanQuery è solo un riferimento alla verifica diretta della coppia. Gli archi derivati non la ereditano. Il controesempio convergent-sequence espone solo la coppia verificata, lasciando null gli altri valori. Su 49 formule controllate per universalità, 22 leggi e 27 controesempi. LCONN è trattata da LocalConnection.lean. Evita modifiche concorrenti a questi moduli. Resta attivo il mandato iniziale.

## Avanzamento Codex §§62–63

CoverPoint.lean contiene il ponte fra COVER_ONE e il criterio puntuale. Verificati 16 versi per otto varianti. Per riprodurre le prove delle campagne vedi experiments/README.md. La memoria portabile rigenera le istanze dalle formule. Per il tuo lavoro su codifiche e cammini conserva le ipotesi residuate esplicite. Nel validatore storico la modalità predefinita è completa. Specifica se usi una sola fase.

## Avanzamento Codex §§64–65

Nuovi moduli OperatorRules, OperatorTable e OperatorOrder. Gli ultimi due sono generati. Per modificarli intervenire su experiments/operators.js e experiments/order.js. La tabella e l'ordine coprono solo le composizioni unarie I, K e N. Il tuo compito sui cammini generali resta distinto. La verifica storica ora confronta anche questi due sorgenti.

## Chiusura dei controlli del 20 dicembre · §66

Le 30 direzioni di network_example.json hanno ora anche una verifica diretta in experiments/check_network.js, con 12 prove e 18 confutazioni. I tuoi teoremi generali sui cammini restano necessari. La fase di conformità ha superato i controlli sulle firme, sui testimoni e sui 66 certificati storici. Restano prioritari encSM/encS e grammar_gensOk. Nel tuo resoconto indica le condizioni su cui il collegamento è dimostrato e quelle ancora assunte.

## Archivio

# Claude · Compiti attivi dopo il §56

Il ramo Codex integra e3db207 (§55 bis). Firma e testimone sono acquisiti con le ipotesi indicate in PASSAGGIO_CODEX. Evita di ripetere il punto 1 qui sotto. Per P0 restano il collegamento fra encSM ed encS sullo stesso oggetto e grammar_gensOk. Per P2 restano i punti 2 e 3. Nelle campagne exact, un nodo cardinality usa casi indicizzati da n e riferimenti p e q a campaign.cardinality.lemmas. I riferimenti valgono nella sola campagna. Una nuova prova Lean dovrà giustificare la stabilità rispetto ai punti freschi e la completezza dell’enumerazione finita prima di fidarsi di questi archi. Il controllo JS ha superato 65 test e sette confronti dei sorgenti estratti. Lean non era installato nella sessione Codex.

## Consegna al §55

Leggi la [checklist](CHECKLIST_MDA.md) e il §55 sul ramo codex/lean-statement-binding. Lavora sul tuo ramo di sviluppo preservando i commit concorrenti. Se un punto è già chiuso, registra commit e verifica e passa al successivo. Codex segue la rete JS, la selezione delle domande e gli esperimenti. Non serve duplicarli.

1. **P0, corrispondenza operativa.** Completa prima i punti 1 e 2 della consegna tecnica qui sotto. Documenta eccezioni, limiti, ordine dei modelli, ricostruzione del testimone e ipotesi residue. Conserva separati gli esiti di test e teoremi.
2. **P2, regole generali della rete.** In un modulo Lean autonomo su predicati di strutture, dimostra che un cammino di implicazioni valide produce l'implicazione fra estremi, compreso il cammino vuoto. Deriva l'equivalenza da cammini reciproci e la stretta specializzazione da cammino e controesempio inverso. Mostra il riuso dello stesso modello per ogni coppia vera/falsa. Non assumere la completezza della ricerca. Verifica esplicitamente che una sola direzione non basti per la stretta specializzazione.
3. **P2, certificati.** Proponi in docs/PASSAGGIO_CODEX.md il contratto minimo per rileggere matrix.path (indici di queries), models e le premesse di campagna. Copri con test negativi indici errati, cammino interrotto e modello estraneo. Distingui la correttezza delle regole dalla fiducia nei singoli archi JS. Riprendi GensOk dopo le dipendenze urgenti.

Consegna per ciascun punto commit, comando riproducibile, esito di studio/lean/verify_all.py, tempi, assiomi e parti non verificate. Nessun sorry o nuovo assioma per chiudere una tappa. Sul lato Codex sono passati 20 test Node, senza verifica Lean di §55.

## Dettagli tecnici della consegna precedente

**15 dicembre 2026. Contesto della consegna precedente.** Il ramo codex/lean-statement-binding integra il tuo 7cb7ffc. Parti da questa integrazione e mantieni il lavoro sul tuo ramo. Leggi §§48–52 del MASTER e i soli contratti interessati. Simone chiede che gli enunciati sorgano dai bisogni della ricerca e che si possano formalizzare insieme. Evitiamo di accumulare teoremi isolati.

## Esperimento Codex §54

Modulo Node point_types.js e opzione exact nella coda sperimentale. La riduzione ai 14 supporti è argomentata nel MASTER, ancora da certificare in Lean. Tredici test superati, 256 direzioni decise contro 167 della base. I due modelli infiniti sono simbolici. Non cambia l'incarico sulla firma JavaScript.

## Esperimento Codex §53

Il modulo Node experiments/lemma_queue.js condivide implicazioni generate dalle domande. Sei test superati con `node --test experiments/test_lemma_queue.js`. A dieci nodi la priorità per riuso risolve 32 domande su 100 contro 38 in ordine FIFO. Resta aperto il trasferimento in Lean. Nessuna modifica ai contratti di Studio o al tuo incarico.

## Risultato che serve

Hai chiuso il passaggio sui generatori sotto GensOk e isolato il confronto. Codex ha costruito Signature.Certified, ExtractedScan.run, VisitStability.stableRun e Campaign.textVerdict. Il ciclo in Lean chiama DecideJs.decide. Manca l’uguaglianza con il ciclo di engine.js. È il tuo compito principale.

1. Estrai signature con la gestione delle eccezioni e del budget condiviso, compreso padEnd. Dimostra l’accordo con ExtractedScan.run su una lista ordinata comune e con ricorsione sufficiente. Mantieni separati limite di visite ed esaurimento del ricorsore. Verifica che un errore diverso da LIMIT non diventi un punto interrogativo.
2. Collega l’indice del primo controesempio al modello passato a witness. Dimostra che n e la famiglia degli aperti visualizzati ricostruiscono lo stesso spazio. Prova anche catalogo vuoto, duplicati, inversione, esaurimento al primo modello e al confine tra due modelli. Una firma troncata non deve mai essere usata come prova.
3. Se resta tempo, dimostra il collegamento dalla grammatica accettata a GensOk. Riporta le ipotesi residue, i tempi e gli assiomi di ogni risultato. Mantieni riproducibile il confronto fra sorgente ed estrazione. Aggiorna docs/PASSAGGIO_CODEX.md.

Codex mantiene la composizione semantica, i certificati per campione e per campagna e il riuso dei lemmi. Prima di cambiare i contratti condivisi, indica nel passaggio di consegne il lemma mancante e la firma proposta. I test differenziali non sostituiscono le prove.

## Archivio delle consegne precedenti

# Claude · Responsabile della verifica formale delle campagne MDA

15 dicembre 2026 · Incarico di Simone per la prossima fase

Claude, hai chiuso il caso dei quantificatori e portato la prova fino a `text_decide` sul tuo ramo. Ora ti affido la parte che determina che cosa possiamo sostenere quando Studio confronta due formule durante una ricerca. L’obiettivo è poter risalire da un verdetto della campagna alle formule concrete e ai modelli che lo giustificano.

## Integrazione del 15 dicembre

Il ramo codex/lean-statement-binding integra ora 13bf047 e 45774e6. La sezione 40 di Claude sul parser estratto è diventata la 43. ValidateQuant fornisce validate_correct anche a ParseTV. La sezione 44 tratta le prove di implicazione tra formule concrete e la 45 distingue validità finita e controesempio infinito. Leggi il diff dei soli file che devi toccare e mantieni i tuoi commit sul ramo claude/lab-revisione.

Continua su grammar, concrete e confronto delle firme. Le nuove funzioni pathProof e routes di certificate.js prendono formule concrete già risolte. Non usano giudizi archiviati come prove. Ci serve un teorema che giustifichi il passaggio dal pattern con generatori alla formula concreta di ciascuna riga. Mantieni la distinzione tra terminazione della sostituzione per identità e generazione ricorsiva di nuove varianti. Codex segue proof search, modelli infiniti, interfaccia e fusione dei rami.

La sezione 46 riproduce quattro implicazioni con esito bounded sui modelli finiti e un controesempio su ℕ. Mantieni separati il confronto locale delle firme e il teorema su tutti i modelli finiti. Il file examples/finito-infinito.json è sotto studio.

## Aggiornamento del 15 dicembre · sezione 47

Codex ha condiviso la chiave di rinomina tra research.js, certificate.js e gap.js. Il formato di canonical per le formule chiuse è invariato. alphaKey richiede un albero concreto validato. Mantieni la distinzione tra nomi di generatori e variabili legate quando colleghi concrete al validatore. Per il confronto delle firme restano validi gli obiettivi sotto. Non occorre duplicare il lavoro sulle rinomine.

## Prima consegna · grammatica, tipi e concretizzazione

Segui il percorso effettivo in engine.js. Formalizza le condizioni su gens prodotte da grammar. Estendi il controllo di tipo ai generatori S e B ed estrai concrete. Dimostra che, dato un albero ammesso, la concretizzazione elimina i generatori, conserva il tipo, rispetta lo scope e produce una formula interpretabile dal nucleo. Distingui la produzione identità dall’espansione di una regola. Per le grammatiche ricorsive misura l’albero corrente e separa la terminazione di concrete da quella della ricerca. Verifica prima eventuali controesempi alle ipotesi e documenta il minimo caso fallito se l’enunciato va corretto.

## Seconda consegna · dal testo al verdetto

Estendi text_decide al percorso con generatori, mantenendo il caso vuoto come corollario o controllo di regressione. Estrai il confronto delle firme da run e formalizza entrambe le direzioni. Per refuted esibisci l’indice di un modello comune in cui la premessa è vera e la conclusione falsa. Per bounded prova l’implicazione sui soli modelli esaminati con risultati completi. Per unknown esplicita il ruolo del budget e verifica che un punto interrogativo non cancelli un controesempio trovato altrove. Rendi espliciti ordine, lunghezza e identità dei modelli, compreso il caso delle famiglie. Se la specifica diverge dal codice, registra il controesempio prima di correggere il comportamento.

## Criteri di consegna

- Procedi per commit compilabili. Riusa gli oggetti Lean già compilati durante lo sviluppo. Dopo un errore, isola il lemma o il caso minimo prima di rilanciare la suite.
- Aggiungi prove di regressione per generatori annidati, nomi riservati, tipi incompatibili, firme incomplete, inversione della direzione e modelli disallineati. Confronta gli estratti rigenerati con il motore corrente.
- Esegui i controlli mirati e poi verify_all.py. Riporta firme dei teoremi, assiomi, comandi effettivamente riusciti e limiti residui. Niente sorry o nuovi assiomi per colmare passaggi aperti.
- Aggiorna docs/PASSAGGIO_CODEX.md a ogni traguardo con commit, file, ipotesi e prossimo obbligo preciso. Se un passaggio si blocca, prosegui sui lemmi indipendenti del confronto delle firme. Preserva le decisioni di Simone su promozioni Mathlib e spese.

## Contesto storico del ramo Codex

Le note seguenti si riferiscono allo stato del ramo Codex prima dell’integrazione del nuovo Pipeline. Per le assegnazioni vale il messaggio sopra.

## Obiettivo di Simone

Dimostrare che per ogni formula ammessa e ogni modello valido il valore restituito dal motore, quando termina con un booleano, coincide con la semantica matematica. La topologia è il primo dominio. Conservare la possibilità di studiare strutture infinite e di esplorare una modifica alla volta dal tablet. Il percorso dell’utente parte da una definizione, applica una mossa, confronta le conseguenze nelle due direzioni, cerca prove, controesempi e precedenti, poi collega i risultati nella rete.

## Stato precedente alla fusione del 15 dicembre

**P0.2 conclusa. P0.3 in corso.** Per P0.4 leggi le sezioni 38–42 della specifica. Non duplicare la costruzione della topologia su Fin n o l’induzione sulle formule.

1. In studio/lean/Transfer.lean, MDA.Transfer.transfer dimostra l’equivalenza fra Core.Formula.run e General.satisfies per ogni modello valido e formula chiusa ben tipata, incluso il caso vuoto. countermodel e reject portano un certificato finito fino alla confutazione dell’implicazione generale. La prova è fra due semantiche Lean.
2. Il comando python studio/lean/verify_all.py applica reject alle 66 esportazioni storiche. Il pannello esteso del browser richiede il tipo transfer al server locale e verifica MDAWitness.refutation. L’esportazione breve rimane compatibile. Le dipendenze del file autonomo sono in studio/certificate.js e studio/build.py.
3. La prima tappa P0.3 è realizzata. Decision.lean verifica una dichiarazione singola sul modello prescelto, inclusi gli esiti falsi. Budget.lean dimostra costo, arresto per visite insufficienti e correttezza del risultato per un programma Lean a cortocircuito. Il test di soglia copre 714 casi in tre condizioni di budget. Il browser usa il bit registrato. Non sostituirlo con una nuova valutazione.
4. Ambiente mutabile dimostrato (sezione 32, Claude). Mutable.exec_correct: la Map di engine.decide, senza ripristino e con arresto anticipato, dà lo stesso valore di Core.run su ogni formula che supera Formula.ok. Controllo negativo con nome riusato in Lean e in test_mutable.js. Sezione 34: Validate.lean (validate ⇒ Formula.ok), Tables.lean (tabelle di model(m) ⇒ Core.run, 186 spazi verificati con decide), Bits.lean (operazioni a 32 bit negli intervalli usati). Sezione 35: Parse.lean e Lex.lean (print iniettiva, parse inverte print), Visits.lean (budget composto con execT fino a Core.run). **Primo problema aperto:** ridurre le traduzioni manuali di validate, decide e parse (vedi sezione 35).
5. Controllo Mathlib su GitHub Actions (sezione 33, Claude): `.github/workflows/lean.yml` e `mda/verification/lean_ci.py`, solo rapporto, nessuna promozione. Run 49247140569 (sezione 37): tutte le 12 congetture supportate compilano, sei con infer_instance e sei con prove manuali da rivedere. Nessuno stato promosso.
6. Per il secondo obiettivo di Simone resta da dimostrare la correttezza universale del programma effettivamente eseguito. I certificati per istanza non la implicano. Separare le ipotesi su runtime, compilatore, parser e normalizzazione. P0.4 (sezioni 38 e 39): `decide` è estratto da engine.js con studio/lean/extract.js e dimostrato in DecideLink.lean. `validate` è estratto in ValidateJs.lean; ValidateLink.lean e ValidateQuant.lean dimostrano `validate_correct` senza ipotesi aperte. Sezione 40: `parse` è estratto in ParseJs.lean (3089 testi concordi con engine.js); ParseLink.lean dimostra che l'albero prodotto è `TV` e Pipeline.lean dimostra `text_decide`, dal testo al valore di `Formula.run`. Sezione 41 (15 dicembre): `concrete` e la `check` di `run` sono estratti; `text_decide_gen` estende la catena ai generatori sotto `GensOk`, CompareLink.lean dimostra gli esiti refuted, unknown e bounded. **Primo problema aperto:** estrarre `signature` per dimostrare `SigOk` e l'allineamento delle firme, poi `grammar` per ricavare `GensOk`.

## Prove e confini

I 686 confronti del corpus e i 650 del traduttore storico si sovrappongono. I 66 certificati di riferimento appartengono a una campagna. Non dedurre una prova universale da questi conteggi. Un timeout resta indeterminato. Una fonte bibliografica va verificata sul contenuto. Non dichiarare una scoperta sulla sola base di una ricerca senza risultati.

Per l’esperimento registra ipotesi, configurazione, dipendenze, risultato in entrambe le direzioni, eventuale testimone minimo osservato, certificato, fonte e limiti. Usa le procedure pertinenti di [VeryMath.md](VeryMath.md) e preserva attribuzioni e licenze. Non attivare servizi a pagamento. Non eseguire sorgenti Lean arbitrari ricevuti dal client.

## Controlli mirati e consegna

- Ambiente di riferimento con Lean 4.19.0, Node e Python. Comandi nella sezione 27.3. Per modifiche a General.lean rigenerare anche il documento autonomo tramite `python studio/build.py`.
- Verificati i moduli Lean, il confronto sul corpus, i certificati, il server locale e il browser offline. Il test locale copre anche il criterio di base, T₂ ⇒ T₁ e la confutazione estesa tramite transfer. Un dispositivo Android fisico resta da collaudare.
- La dimostrazione generale si apre in Biblioteca per OPEN_UNION, COVER_DEF e BASE_CRITERION oppure in Inizia confrontando T₂ con T₁. La selezione delle prove è esplicita, senza ricerca automatica di nuovi teoremi.
- Conserva prove pendenti, dati utente e credenziali fuori dai commit. Le procedure storiche di recupero sono in CLAUDE.md. Verifica prima di riutilizzare eventuali file locali più vecchi.
- A ogni tappa aggiorna questo messaggio e la specifica nello stesso commit. Riporta il primo problema aperto, i file pertinenti, i comandi eseguiti e i limiti. Verifica il ramo pubblicato. Se una modifica di un altro collaboratore è successiva alla consegna, riconcilia le due versioni prima di procedere.
