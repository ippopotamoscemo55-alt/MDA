MDA — Mathematical Discovery Automation

Master prompt di sviluppo, audit architetturale e completamento del sistema

**Stato al 15 dicembre 2026.** Il ramo codex/lean-statement-binding integra il contributo 7cb7ffc di Claude. Leggere §§48–52 e le ipotesi di §38. La priorità è la semantica comune. Il corpus dei risultati deve emergere dalle campagne e dalle necessità dimostrative. La corrispondenza con l’intero programma JavaScript rimane aperta.

0. Mandato generale e contesto del progetto

Riprendiamo lo sviluppo di MDA, un sistema autonomo di esplorazione, variazione e scoperta matematica, inizialmente concentrato sulla topologia generale, ma concepito per essere estensibile ad altri ambiti della matematica.

Repository: https://github.com/ippopotamoscemo55-alt/MDA

Ramo di sviluppo da verificare: "codex/lean-statement-binding"

Non voglio semplicemente un generatore di formule, un verificatore di proprietà topologiche finite o una rappresentazione grafica di risultati matematici. Voglio costruire un ambiente di ricerca nel quale sia possibile partire da oggetti, definizioni, assiomi e teoremi, modificarne sistematicamente la struttura, studiare le conseguenze delle modifiche e accumulare conoscenza matematica attraverso una rete che evolva nel tempo.

L'ambizione architetturale del progetto deve essere paragonabile, pur nella gradualità dello sviluppo e nei limiti delle risorse disponibili, a quella dei moderni sistemi di automated mathematical discovery e formal mathematical reasoning.

Considerati autorizzato a modificare, riorganizzare, sostituire o rifondare qualsiasi componente del progetto, purché le decisioni siano motivate, documentate, verificabili e coerenti con l'obiettivo generale.

Non limitarti a suggerire modifiche: implementale, testale e documentale direttamente nel repository.

---

1. Recupero del lavoro precedente

Prima di qualsiasi nuova implementazione, ricostruisci lo stato effettivo del progetto.

Esamina entrambi i branch, "master" e "codex/lean-statement-binding", e in particolare:

- "docs/CONSEGNA_RETE_CLAUDE.md"
- "docs/ARCHITETTURA_MDA.md"
- "studio/README.md"
- "studio/MDA-Studio.html"
- "core/"
- "database/"
- "networkData", decomprimendone il contenuto;
- test, certificati formali, campagne di riferimento, registro delle attività e ultimi commit.

Verifica lo stato Git, le eventuali modifiche non integrate, i task incompleti, le divergenze tra branch e le funzionalità lasciate a metà dalle precedenti sessioni.

Le informazioni tecniche riportate nel presente documento derivano da un audit precedente: trattale come una base di lavoro da verificare rispetto allo stato corrente del codice.

Completa prioritariamente il lavoro già avviato, soprattutto quello relativo alla verifica formale, al collegamento degli enunciati ai certificati Lean e all'integrità della rete.

Non ricostruire inutilmente ciò che funziona.

Prima di procedere, restituiscimi:

A. Una spiegazione comprensibile anche a chi non programma, nella quale descrivi lo stato effettivo del progetto, ciò che è stato completato e ciò che manca.

B. Un piano operativo ordinato per priorità, con dipendenze, criteri di completamento e risultati attesi.

Dopo questa restituzione, procedi autonomamente con l'implementazione, senza attendere ulteriori autorizzazioni per ogni singolo passaggio tecnico.

---

2. La dottrina MDA: principio fondativo del sistema

L'intero progetto deve rispettare questa sequenza:

«Definizione → Variazione → Nuovo oggetto matematico → Analisi → Classificazione → Relazioni → Congetture → Dimostrazioni o confutazioni → Espansione cumulativa della rete.»

Più precisamente, il sistema deve essere in grado di:

1. Acquisire una definizione matematica, rappresentandone formalmente la struttura.
2. Identificarne gli oggetti, i domini, i quantificatori, i predicati, gli operatori, le ipotesi e le relazioni.
3. Applicare trasformazioni formalmente ammissibili.
4. Generare nuove definizioni, proprietà, costruzioni o enunciati.
5. Individuare formulazioni mal tipate, contraddittorie, tautologiche, ridondanti o degeneri.
6. Verificare se una variazione coincide con una nozione matematica già conosciuta.
7. Cercare esempi, controesempi e modelli discriminanti.
8. Studiare implicazioni, equivalenze, indipendenze e incompatibilità.
9. Formulare congetture matematicamente significative.
10. Tentare dimostrazioni o confutazioni, eventualmente aggiungendo ipotesi.
11. Generare teoremi, lemmi e corollari a partire dai risultati acquisiti.
12. Collegare i risultati alla rete esistente, conservandone provenienza, dipendenze e stato epistemico.
13. Utilizzare i risultati ottenuti come nuovi punti di partenza.

La rete non deve essere una semplice visualizzazione statica: deve costituire la memoria matematica cumulativa del sistema.

Una definizione nata da una variazione deve poter diventare a sua volta una radice esplorativa, senza perdere la propria genealogia.

2.1 Distinzione fondamentale

Il sistema deve distinguere rigorosamente:

- generazione di una formula;
- validità sintattica e tipologica;
- consistenza rispetto a una teoria;
- soddisfacibilità in un modello;
- validità su una famiglia finita di modelli;
- equivalenza sintattica;
- equivalenza semantica dimostrata;
- congettura;
- teorema dimostrato;
- risultato già presente nella letteratura;
- candidato risultato originale.

L'assenza di controesempi finiti non costituisce una dimostrazione universale. Analogamente, l'assenza di risultati bibliografici non dimostra l'originalità di una scoperta.

Queste distinzioni devono essere incorporate nei dati, nei motori di ricerca e nell'interfaccia, non soltanto nella documentazione.

---

3. Audit architetturale del sistema esistente

Ricostruisci l'architettura complessiva, spiegando come dialogano "core/", "database/", "studio/", "docs/" e i diversi motori.

Secondo l'audit precedente, "MDA-Studio.html" comprende i seguenti sottosistemi.

3.1 Motore MDA

"MDA(spaces)" implementa un parser e un esploratore BFS per il linguaggio "MDA/1", basato su S-expression tipate.

Domini:

- "X": punti;
- "O": aperti;
- "C": chiusi;
- "S": sottoinsiemi.

Operatori booleani:

"and", "or", "imp", "iff", "not".

Operatori insiemistici e topologici:

"in", "eq", "sub", "disj", "same", "open", "closed", "cl", "int", "neg", "meet", "join", "sing".

Sono inoltre presenti generatori ricorsivi "gen" e regole di riscrittura "=>".

La valutazione avviene mediante bitmask su "SPACES", contenente topologie finite da zero a cinque punti.

3.2 Verificatore indipendente

"MDACheck(engine)" utilizza strutture "Set" JavaScript indipendenti dalle bitmask del motore principale.

Ricontrolla gli assiomi topologici dei testimoni e verifica tautologie proposizionali mediante "propositional", entro determinati limiti computazionali.

Verifica l'effettiva indipendenza dei due motori e amplia i test differenziali.

3.3 Motore di ricerca

"MDAResearch(engine, checker)" comprende:

- rilevamento dei disaccordi tra verificatori;
- canonicalizzazione mediante indici di De Bruijn;
- assegnazione di priorità;
- euristica M9 per la riparazione delle congetture mediante ipotesi ausiliarie.

Il pool di ipotesi M9 comprendeva "T0", "T1", "T3", "T4", "CONN", "T2-M3".

Verifica come estendere tale meccanismo oltre l'aggiunta di una singola ipotesi predefinita.

3.4 Esportatore Lean

"MDALean(engine, checker)" genera certificati ".lean" relativi a controesempi finiti, anche mediante enunciati della forma:

theorem certificate : ... = true := by decide

Sono presenti certificati e impronte SHA-256 in "FORMAL.hashes", nonché riferimenti a Lean 4.19.0.

Verifica:

- quali certificati siano stati effettivamente compilati;
- quali enunciati matematici certifichino;
- come siano collegati alla formula originale;
- se la traduzione preservi la semantica;
- quali parti del processo siano automatiche;
- quali richiedano ancora interventi manuali.

Non confondere la certificazione di un calcolo finito con la dimostrazione formale di un enunciato generale.

3.5 Rete e persistenza

L'audit precedente riportava:

- 40 radici matematiche;
- 1.639 nodi iniziali;
- 1.805 nodi dopo la campagna di riferimento;
- 19 esplorazioni riproducibili;
- 12 radici e 6 varianti dotate di formule eseguibili.

Le viste principali erano "#atlas", "#lab", "#campaign", "#register".

La persistenza utilizzava "localStorage['mdastudio1']" e "IndexedDB['mda.rete.1']".

Verifica questi dati e individua eventuali duplicazioni tra il motore Python e quello JavaScript, problemi di sincronizzazione, limiti di persistenza e rischi di perdita delle informazioni.

3.6 Criticità già individuate

Verifica e affronta prioritariamente:

- deduplicazione BFS basata su "print(t)" anziché sulla forma canonica;
- esplorazioni ridondanti dovute a rinominazioni e simmetrie;
- insufficienza della classificazione puramente proposizionale;
- equivalenze topologiche elementari non riconosciute;
- identificazione impropria di equivalenze sulla base di profili finiti coincidenti;
- insufficiente copertura delle radici;
- ponti limitati all'alfa-equivalenza e alle riparazioni M9;
- assenza di una pipeline completa per la generazione di teoremi, lemmi e corollari.

Fornisci una valutazione dello stato del progetto per sottosistema, distinguendo prototipo, funzionalità sperimentale, componente stabile e componente mancante.

Non assegnare una percentuale complessiva arbitraria: se utilizzi percentuali, definisci prima i criteri rispetto ai quali sono calcolate.

---

4. Costruzione del corpus matematico di topologia generale

Voglio che MDA disponga di un corpus strutturato, sufficientemente ampio da costituire una base autentica per l'esplorazione matematica.

Non limitarti alle 40 radici esistenti.

4.1 Audit delle radici

Decomprimi "networkData" e confronta tutte le radici con "mappings", "properties", le definizioni formali e gli eventuali dati presenti nel backend.

Secondo l'audit precedente, risultavano mappate le radici:

"T0", "T1", "T2", "T3", "T4", "CONN", "CHIU", "INT", "DENS", "FRON", "ISOL", "DER".

E le varianti:

"T2-M2", "T2-M3", "T2-M5", "T2-M8", "CHIU-M7-V20", "CHIU-M8-V20".

Formalizza tutte le radici attualmente esprimibili in "MDA/1".

4.2 Organizzazione del corpus

Costruisci un corpus che comprenda almeno:

- assiomi e strutture topologiche;
- aperti, chiusi e intorni;
- basi e sottobasi;
- chiusura, interno, frontiera ed esterno;
- punti isolati, di accumulazione e di aderenza;
- densità e separabilità;
- assiomi di separazione;
- connessione e proprietà correlate;
- compattezza e sue varianti;
- proprietà di numerabilità;
- continuità e applicazioni topologiche;
- omeomorfismi e immersioni;
- sottospazi, prodotti, somme e quozienti;
- topologie iniziali e finali;
- convergenza di successioni, reti e filtri;
- proprietà locali, ereditarie e invarianti topologici.

Ogni voce del corpus dovrebbe contenere:

- identificatore stabile;
- denominazione e sinonimi;
- definizione matematica;
- formulazione in linguaggio naturale;
- rappresentazione formale;
- tipi e domini;
- eventuali convenzioni adottate;
- definizioni equivalenti;
- dipendenze;
- esempi e controesempi;
- riferimenti bibliografici verificabili;
- eventuale corrispondenza con Mathlib;
- stato di formalizzazione;
- limiti della verifica automatica.

4.3 Formule candidate già individuate

Le formule seguenti costituiscono materiale di partenza. Devono essere controllate sintatticamente, semanticamente e bibliograficamente prima dell'integrazione.

R₀ — Simmetrico

(all x X (all y X (imp (in x (cl (sing y))) (in y (cl (sing x))))))

R₁ — Preregolare

(all x X (all y X (imp (not (same (cl (sing x)) (cl (sing y)))) (ex U O (ex V O (and (in x U) (and (in y V) (disj U V))))))))

T₂½ — Urysohn

(all x X (all y X (imp (not (eq x y)) (ex U O (ex V O (and (in x U) (and (in y V) (disj (cl U) (cl V)))))))))

Normalità completa, senza assumere T₁

(all A S (all B S (imp (and (disj (cl A) B) (disj A (cl B))) (ex U O (ex V O (and (sub A U) (and (sub B V) (disj U V))))))))

Semiregolare

(all x X (all U O (imp (in x U) (ex V O (and (in x V) (sub (int (cl V)) U))))))

Estremamente sconnesso

(all U O (open (cl U)))

Topologia a partizione

(all U O (closed U))

Door space

(all A S (or (open A) (closed A)))

Submassimale

(all A S (imp (all x X (in x (cl A))) (open A)))

Risolvibile

(ex A S (ex B S (and (disj A B) (and (all x X (in x (cl A))) (all y X (in y (cl B)))))))

Ultraconnesso

(all A C (all B C (imp (and (ex x X (in x A)) (ex y X (in y B))) (not (disj A B)))))

Privo di punti isolati

(all x X (in x (cl (neg (sing x)))))

Totalmente separato

(all x X (all y X (imp (not (eq x y)) (ex U O (and (closed U) (and (in x U) (not (in y U))))))))

Totalmente sconnesso

(all K S (imp (all A O (all B O (imp (and (sub K (join A B)) (disj K (meet A B))) (or (sub K A) (sub K B))))) (all x X (all y X (imp (and (in x K) (in y K)) (eq x y))))))

Localmente connesso

(all x X (all U O (imp (in x U) (ex V O (and (in x V) (and (sub V U) (all A O (all B O (imp (and (sub V (join A B)) (disj V (meet A B))) (or (sub V A) (sub V B)))))))))))

Sobrio

Formalizzare la proprietà secondo cui ogni chiuso irriducibile non vuoto è la chiusura di un unico punto.

Verificare attentamente la definizione di irriducibilità e l'esprimibilità entro i limiti del parser.

Proprietà dell'operatore di chiusura

Monotonia:

(all A S (all B S (imp (sub A B) (sub (cl A) (cl B)))))

Estensività:

(all A S (sub A (cl A)))

Additività:

(all A S (all B S (same (cl (join A B)) (join (cl A) (cl B)))))

Completa il corpus degli assiomi di Kuratowski e delle proprietà duali dell'interno.

4.4 Estensione del linguaggio

Distingui:

1. Nozioni già esprimibili in "MDA/1".
2. Nozioni esprimibili mediante abbreviazioni o definizioni derivate.
3. Nozioni che richiedono nuovi tipi, operatori o domini.
4. Nozioni che richiedono una semantica non riducibile ai modelli finiti attuali.

Particolare attenzione a:

- famiglie arbitrarie di sottoinsiemi;
- ricoprimenti e sottoricoprimenti finiti;
- quantificazione su più spazi;
- funzioni tra spazi;
- numerabilità e cardinalità;
- successioni, reti e filtri;
- funzioni continue a valori reali;
- costruzioni di spazi topologici.

Progetta un'eventuale evoluzione verso "MDA/2", preservando la compatibilità con il corpus precedente.

Valuta quali costrutti implementare direttamente e quali delegare a Lean/Mathlib.

Non introdurre formalismi soltanto per aumentare il numero di definizioni: ogni estensione deve essere accompagnata da una semantica precisa.

---

5. Formalizzazione delle mosse matematiche

La variazione delle definizioni costituisce il cuore del progetto. Deve diventare un sottosistema matematicamente strutturato, non una raccolta di sostituzioni testuali.

5.1 Modello dati Move

Progetta una struttura "Move" che includa almeno:

- identificatore;
- categoria;
- descrizione matematica;
- descrizione in linguaggio naturale;
- sottoalbero bersaglio;
- condizioni di applicabilità;
- tipi coinvolti;
- precondizioni semantiche;
- trasformazione dell'AST;
- effetto logico previsto;
- eventuale certificato di correttezza;
- costo computazionale;
- provenienza;
- reversibilità;
- risultati delle verifiche.

L'effetto logico deve poter assumere almeno i valori:

"strengthen", "weaken", "equivalent", "incomparable", "unknown".

Non classificare come incomparabili due formule soltanto perché la loro relazione non è ancora conosciuta.

5.2 Tassonomia delle mosse

Formalizza famiglie di trasformazioni relative a:

- quantificatori;
- ordine e ambito dei quantificatori;
- domini;
- connettivi logici;
- predicati;
- operatori insiemistici;
- operatori topologici;
- introduzione di oggetti ausiliari;
- aggiunta o rimozione di ipotesi;
- sostituzione di definizioni equivalenti;
- dualizzazione;
- generalizzazione;
- specializzazione;
- composizione di proprietà;
- trasformazione di teoremi;
- riparazione di congetture confutate.

Ogni famiglia deve essere estensibile mediante un registro di trasformazioni.

5.3 Polarità e monotonia

Implementa un'analisi della polarità sintattica lungo il percorso dalla radice al sottoalbero.

Considera:

- polarità positiva;
- polarità negativa sotto negazione o antecedente di un'implicazione;
- contesti misti o privi di monotonia garantita;
- monotonia e antitonia degli operatori nei singoli argomenti.

Esempi:

- "∀x∃y → ∃y∀x": rafforzamento, sotto le opportune condizioni sui domini e sulle dipendenze.
- "∃y∀x → ∀x∃y": indebolimento.
- Sotto un quantificatore universale, restringere il dominio da "S" a "O" indebolisce la formula.
- Sotto un quantificatore esistenziale, restringere il dominio la rafforza.
- Sostituire "disj(A,B)" con "disj(cl(A),B)" rafforza la condizione.
- Sostituire "or" con "and" rafforza una formula in posizione positiva.
- Sostituire "sub" con "same" rafforza la relazione.

Considera esplicitamente domini vuoti, dipendenze tra variabili, cattura delle variabili e cambiamenti di scope.

Le equivalenze note devono essere utilizzate anche per la canonicalizzazione e la riduzione dello spazio di ricerca:

- doppia negazione;
- dualità chiusura/interno;
- dualità aperto/chiuso mediante complementare;
- commutatività;
- alfa-rinominazione;
- ulteriori equivalenze dimostrate.

Non utilizzare l'etichetta "equivalent" senza una giustificazione formale o una regola semanticamente valida.

---

6. Editor matematico interattivo basato sull'AST

Voglio poter manipolare una definizione direttamente, senza conoscere il codice sottostante.

L'editor deve consentire di cliccare su ciascun elemento della formula matematica e visualizzare le trasformazioni applicabili.

Per esempio, data una definizione di Hausdorff, devo poter selezionare un quantificatore, un aperto, una relazione di appartenenza o la condizione di disgiunzione e modificarli attraverso un menu contestuale.

6.1 Interazioni

Selezionando un quantificatore:

- invertirlo;
- spostarlo nello scope;
- cambiarne il dominio;
- introdurre un nuovo quantificatore;
- modificare le dipendenze.

Selezionando un insieme:

- applicare chiusura, interno o complementare;
- rimuovere un operatore;
- combinarlo con un altro insieme;
- sostituirlo con un termine compatibile.

Selezionando un predicato o un connettivo:

- rafforzarlo;
- indebolirlo;
- negarlo;
- sostituirlo;
- applicare regole di riscrittura compatibili.

Le operazioni devono essere tipate e rispettare lo scope delle variabili.

Ogni elemento selezionabile può essere identificato mediante un percorso AST, per esempio "data-path="0.3.1"".

6.2 Anteprima e confronto

Prima di applicare una mossa, mostra:

- formula originale;
- formula risultante;
- parte modificata;
- significato matematico della trasformazione;
- effetto logico previsto;
- eventuali condizioni necessarie.

Dopo l'applicazione, consentimi di avviare immediatamente la ricerca automatica sulla nuova definizione.

Prevedi annullamento, ripristino, cronologia e composizione di più mosse.

6.3 Suggeritore intelligente

Il sistema deve suggerire le 3–5 mosse più promettenti sul nodo selezionato.

La priorità dovrebbe tenere conto di:

- distanza dalle definizioni note;
- ridondanza sintattica e semantica;
- capacità di discriminare modelli;
- non banalità;
- connessioni potenziali con altri nodi;
- costo computazionale;
- risultati delle esplorazioni precedenti;
- possibilità di ottenere un enunciato dimostrabile.

Integra M9 come famiglia di mosse di riparazione, estendendolo progressivamente alla ricerca di combinazioni di ipotesi e alla loro minimizzazione.

La ricerca non deve limitarsi alle trasformazioni suggerite: l'utente deve poter esplorare anche mosse alternative.

---

7. Motore autonomo di scoperta matematica

Progetta un ciclo di ricerca che possa funzionare senza il mio intervento continuo.

L'utente deve poter fornire una definizione, una proprietà, una domanda, un teorema o una radice e delegare al sistema l'esplorazione.

7.1 Pipeline

La pipeline dovrebbe comprendere:

1. Acquisizione e formalizzazione dell'input.
2. Analisi strutturale.
3. Generazione di mosse ammissibili.
4. Selezione delle trasformazioni.
5. Generazione di candidati.
6. Canonicalizzazione e deduplicazione.
7. Ricerca di esempi e controesempi.
8. Confronto con il corpus.
9. Ricerca di relazioni logiche.
10. Formulazione di congetture.
11. Tentativi di dimostrazione.
12. Ricerca bibliografica.
13. Classificazione dei risultati.
14. Inserimento nella rete.
15. Selezione di nuovi nodi da esplorare.

7.2 Architettura modulare e multiagentica

Valuta un'architettura nella quale i ruoli siano distinti:

- orchestratore della ricerca;
- generatore di variazioni;
- selettore delle strategie;
- analizzatore matematico;
- ricercatore di controesempi;
- classificatore;
- dimostratore;
- verificatore indipendente;
- ricercatore bibliografico;
- curatore della rete.

Questi ruoli non devono necessariamente corrispondere ad altrettanti LLM. Utilizza algoritmi deterministici, procedure simboliche, motori di ricerca, proof assistant e modelli linguistici soltanto dove risultano effettivamente utili.

I moduli devono comunicare mediante interfacce esplicite e risultati strutturati.

7.3 Strategie esplorative

Non affidarti esclusivamente alla BFS.

Valuta e confronta:

- BFS con deduplicazione canonica;
- best-first search;
- beam search;
- ricerca orientata a obiettivi;
- esplorazione guidata dai controesempi;
- ricerca di ipotesi minime;
- strategie adattive basate sui risultati precedenti.

Introduci budget configurabili, checkpoint, possibilità di interrompere e riprendere le esplorazioni, tracciamento delle decisioni e riproducibilità.

Il sistema deve poter lavorare autonomamente per campagne successive, senza dipendere dalla memoria conversazionale di Claude o ChatGPT.

---

8. Rete matematica cumulativa

Recupera pienamente il concetto originario della rete delle variazioni.

La rete deve rappresentare non soltanto la genealogia delle definizioni, ma anche le relazioni matematiche tra oggetti provenienti da radici differenti.

8.1 Tipologie di nodi

Prevedi almeno:

- definizioni;
- assiomi;
- proprietà;
- costruzioni;
- esempi;
- controesempi;
- congetture;
- lemmi;
- teoremi;
- corollari;
- dimostrazioni;
- riferimenti bibliografici.

8.2 Tipologie di archi

Prevedi relazioni quali:

- deriva mediante una mossa;
- implica;
- è implicato da;
- è equivalente a;
- è incompatibile con;
- generalizza;
- specializza;
- utilizza come ipotesi;
- costituisce un controesempio;
- è dimostrato mediante;
- è documentato nella letteratura.

Distingui gli archi genealogici dagli archi semantici.

Ogni relazione deve avere uno stato di verifica, una provenienza e, quando disponibile, un certificato.

8.3 Ponti tra radici

La scoperta di ponti costituisce una funzione centrale.

Una variazione nata dalla definizione di chiusura potrebbe, per esempio, coincidere con una proprietà di separazione oppure implicare una forma di connessione.

Il sistema deve cercare attivamente queste connessioni.

Non voglio quaranta alberi isolati, ma una rete matematica interconnessa che accumuli risultati e li riutilizzi.

---

9. Classificazione epistemica e generazione di teoremi

Implementa un classificatore esplicito, evitando di confondere risultati sperimentali e risultati dimostrati.

Possibili stati:

- non analizzato;
- mal formato;
- tautologico, con giustificazione;
- contraddittorio, con giustificazione;
- soddisfacibile in almeno un modello;
- equivalente sintatticamente;
- equivalente mediante una dimostrazione;
- coincidente sui modelli finiti esaminati;
- distinto mediante un controesempio;
- congettura non confutata;
- confutato;
- formalmente dimostrato;
- noto in letteratura;
- originalità non accertata;
- candidato risultato originale.

Questi stati possono appartenere a dimensioni distinte e non devono necessariamente essere mutuamente esclusivi.

9.1 Generazione di enunciati

A partire dalle relazioni emerse durante l'esplorazione, il sistema deve poter generare candidati teoremi della forma:

- "P ⇒ Q";
- "P ⇔ Q";
- "P ∧ H ⇒ Q";
- incompatibilità tra proprietà;
- esistenza di oggetti con determinate caratteristiche.

Deve inoltre poter identificare ipotesi superflue, formulare risultati intermedi e ricavare conseguenze mediante composizione di relazioni dimostrate.

9.2 Integrazione Lean

Costruisci progressivamente una pipeline che colleghi:

- formula MDA;
- traduzione semantica;
- enunciato Lean;
- tentativo di dimostrazione;
- verifica mediante il kernel;
- certificato;
- nodo e relazioni nella rete.

Sfrutta Mathlib dove opportuno.

Prevedi la generazione automatica di scheletri di dimostrazione e l'uso di tattiche, procedure decisionali o agenti dimostrativi.

Un file Lean contenente "sorry", assiomi non autorizzati o enunciati non corrispondenti alla formula originale non deve essere classificato come dimostrazione completata.

---

10. Ricerca bibliografica e controllo dell'originalità

Potenzia la ricerca bibliografica esistente, attualmente basata almeno in parte su Crossref e dati locali.

Il sistema dovrebbe confrontare i candidati con:

- corpus interno;
- definizioni equivalenti;
- sinonimi matematici;
- Mathlib;
- articoli e monografie;
- archivi e banche dati matematiche accessibili.

La ricerca non deve basarsi esclusivamente sulla somiglianza lessicale.

Registra query, fonti consultate, risultati, possibili corrispondenze e limiti della ricerca.

Non inventare riferimenti bibliografici e non dichiarare inedito un risultato soltanto perché non è stato trovato.

Prevedi modalità offline e online, mantenendo facoltativi i servizi esterni.

---

11. Redesign complessivo della UI/UX

L'interfaccia attuale è troppo tecnica, affollata e poco intuitiva.

La mappa radiale con paginazione rigida, i numerosi pannelli "<details>" e la separazione poco chiara tra Rete, Laboratorio e Verifica rendono difficile comprendere il funzionamento complessivo.

Voglio un'applicazione che possa utilizzare anche senza competenze di programmazione.

Non limitarti a modificare colori e font: riprogetta l'architettura dell'informazione e i flussi di interazione.

11.1 Ambiente di lavoro

Organizza l'applicazione attorno a funzioni riconoscibili:

Esplora: consulta il corpus e la rete matematica.

Laboratorio: modifica definizioni, applica mosse e formula domande.

Ricerca: avvia e monitora campagne autonome.

Verifica: analizza esempi, controesempi, congetture e dimostrazioni.

Risultati: consulta e organizza le conoscenze acquisite.

Registro: conserva attività, decisioni, errori e stato delle campagne.

Valuta questa organizzazione e modificala se individui una struttura più funzionale.

11.2 Visualizzazione della rete

Implementa una rete navigabile con:

- zoom e spostamento;
- ricerca;
- filtri;
- espansione progressiva dei nodi;
- visualizzazione delle genealogie;
- ponti tra radici;
- distinzione grafica degli stati epistemici;
- scheda dettagliata del nodo;
- navigazione tra antenati, discendenti e relazioni.

Evita di mostrare migliaia di nodi simultaneamente senza una strategia di aggregazione.

11.3 Controesempi visivi

Rendi i modelli topologici finiti comprensibili anche visivamente.

Valuta rappresentazioni mediante:

- punti e sottoinsiemi;
- aperti e chiusi;
- intorni minimi;
- diagrammi dell'ordine di specializzazione;
- evidenziazione delle variabili coinvolte;
- confronto tra proprietà soddisfatte e violate.

Il sistema deve spiegare perché un determinato modello costituisca un controesempio, non soltanto mostrarne la codifica.

11.4 Compatibilità

L'interfaccia deve funzionare bene su tablet Android, con interazioni touch, layout adattivo, leggibilità delle formule e navigazione senza mouse.

Privilegia un design sobrio, scientifico e contemporaneo.

---

12. Rifondazione della composizione guidata

La modalità "#guided", denominata «Formula una domanda senza codice», deve essere riprogettata.

Secondo l'audit precedente, "guided()" impostava:

rules: '',
domains: false,
flip: false,
swap: true

Ciò comportava esplorazioni prive di varianti utili quando le formule non contenevano quantificatori adiacenti trasformabili.

Inoltre:

- i valori predefiniti non producevano necessariamente distinzioni significative;
- il pulsante «Mostra formula» chiudeva la guida;
- l'utente veniva trasferito al codice grezzo.

12.1 Comportamento desiderato

L'utente deve poter formulare domande come:

- La proprietà P implica Q?
- Quali ipotesi rendono vera questa implicazione?
- Cosa accade modificando questa definizione?
- Esistono spazi che soddisfano P ma non Q?
- Quali proprietà sono equivalenti a questa?
- Quali nuove definizioni posso ottenere da questa radice?

La guida deve costruire automaticamente una configurazione di ricerca coerente con la domanda.

Deve selezionare mosse, domini, regole, strategie e budget appropriati.

L'utente deve poter vedere e modificare la formula senza abbandonare la modalità guidata.

12.2 Patch precedente da valutare

Era stata proposta una funzione "guidedRulesFor(src)" che integrava "startRules" con regole quali:

duale_stato: (closed $a) => (open $a)
chiudi_stato: (open $a) => (closed $a)
interno: (cl $a) => (int $a)
chiusura_id: (int $a) => (cl $a)

La configurazione prevedeva:

swap: true,
domains: !hasAdjQuant,
flip: false,
depth: 2,
max: 30,
size: 4

Erano inoltre previsti controlli sui limiti del parser, costruzione automatica delle query bibliografiche e avvio diretto dell'esplorazione.

Considera questa patch un possibile intervento transitorio, non la soluzione architetturale definitiva.

La nuova implementazione dovrebbe derivare le trasformazioni dall'AST e dal registro delle mosse, anziché affidarsi prevalentemente a espressioni regolari e regole testuali.

Le sostituzioni tra aperto e chiuso o tra interno e chiusura sono variazioni, non equivalenze in generale: classificale correttamente.

---

13. Tripla rappresentazione delle formule

Introduci un selettore globale e persistente che consenta di passare tra tre rappresentazioni.

Modalità 1 — Codice MDA

Rappresentazione tecnica, utile per modifica avanzata, importazione ed esportazione.

Modalità 2 — Notazione matematica

Utilizzo dei simboli matematici convenzionali:

"∀", "∃", "∈", "⊆", "∩", "∪", "⇒", "⇔", "¬", "∅", chiusura, interno e complementare.

Modalità 3 — Linguaggio naturale

Traduzione in italiano matematicamente rigoroso e leggibile.

La traduzione deve preservare:

- ordine dei quantificatori;
- scope;
- dipendenze;
- implicazioni;
- negazioni;
- condizioni necessarie e sufficienti.

Non deve essere una semplice sostituzione dei simboli con parole.

Le tre modalità devono derivare dalla stessa rappresentazione strutturale, evitando divergenze semantiche.

Il selettore deve essere disponibile in tutte le viste, comprese Rete, Editor, Verifica, Risultati e Albero.

---

14. Autonomia, portabilità e indipendenza dai servizi esterni

Il progetto deve essere utilizzabile senza dipendere obbligatoriamente da GitHub Codespaces, Claude, ChatGPT o servizi cloud a pagamento.

Il mio dispositivo di riferimento è un tablet Android. Non possiedo competenze di programmazione sufficienti per amministrare quotidianamente un'infrastruttura complessa.

Progetta quindi un'architettura progressiva:

Livello locale leggero: applicazione browser offline-first, corpus, editor, rete, esplorazione e verifica finita.

Livello locale avanzato: eventuale backend Python eseguibile mediante Termux o altri ambienti compatibili, database persistente e campagne di ricerca più articolate.

Livello formale: integrazione con Lean e Mathlib su un ambiente compatibile, anche separato dal dispositivo principale se necessario.

Livello opzionale AI: possibilità di collegare modelli locali o API esterne mediante adattatori sostituibili.

Valuta realisticamente i limiti hardware e computazionali.

Non sacrificare l'intera architettura per mantenere tutto in un singolo HTML, ma non eliminare la possibilità di utilizzare una versione autonoma e portatile.

Il sistema deve poter funzionare almeno nelle sue componenti essenziali senza costi ricorrenti.

---

15. Roadmap incrementale

Organizza il lavoro in fasi delimitate.

Fase 0 — Recupero e stabilizzazione

- Audit del repository.
- Completamento del lavoro precedente.
- Verifica dei certificati.
- Ripristino dei test.
- Documentazione dello stato reale.

Fase 1 — Fondamenti matematici

- Audit ed espansione del corpus.
- Semantica del linguaggio.
- Canonicalizzazione.
- Classificazione epistemica.
- Tassonomia delle mosse.

Fase 2 — Motore esplorativo

- Registro delle trasformazioni.
- Deduplicazione.
- Strategie di ricerca.
- Suggeritore.
- Riparazione delle congetture.
- Ricerca di ponti.

Fase 3 — Esperienza utente

- Redesign della UI.
- Editor AST interattivo.
- Composizione guidata.
- Tripla rappresentazione.
- Visualizzazione dei controesempi.

Fase 4 — Scoperta e formalizzazione

- Generazione di congetture.
- Generazione di candidati teoremi.
- Integrazione Lean/Mathlib.
- Verifica delle dimostrazioni.
- Ricerca bibliografica.

Fase 5 — Autonomia e consolidamento

- Orchestrazione delle campagne.
- Checkpoint e ripresa.
- Persistenza.
- Benchmark.
- Portabilità.
- Distribuzione e documentazione finale.

Puoi modificare l'ordine delle fasi quando esistono dipendenze tecniche che lo richiedano, motivando le decisioni.

---

16. Test, benchmark e criteri di completamento

Non considerare completata una funzionalità soltanto perché compare nell'interfaccia.

Ogni componente deve essere accompagnato da test appropriati.

Costruisci benchmark che misurino:

- correttezza delle trasformazioni;
- correttezza della traduzione formale;
- riconoscimento delle equivalenze;
- capacità di individuare controesempi;
- riduzione dei duplicati;
- qualità dei ponti;
- capacità di riscoprire risultati noti;
- qualità delle congetture;
- dimostrazioni formalmente verificate;
- prestazioni;
- riproducibilità;
- usabilità.

Utilizza inizialmente risultati noti della topologia generale come controlli positivi e negativi.

Verifica che il sistema riesca a ricostruire autonomamente almeno una parte delle relazioni matematiche note, senza che tali relazioni siano semplicemente inserite a priori come risultati della ricerca.

La v1 può essere considerata funzionalmente completata quando un utente può:

1. Aprire l'applicazione senza configurazioni complesse.
2. Selezionare o inserire una definizione.
3. Modificarla mediante l'editor interattivo.
4. Avviare una ricerca autonoma.
5. Ottenere variazioni non ridondanti.
6. Consultare esempi e controesempi.
7. Ottenere relazioni e congetture correttamente classificate.
8. Consultare eventuali dimostrazioni e certificati.
9. Esplorare i nuovi nodi e i ponti nella rete.
10. Salvare, esportare e riprendere il lavoro.

La v1 non deve necessariamente risolvere problemi matematici aperti. Deve però costituire un ambiente autenticamente operativo, estensibile e verificabile di ricerca matematica.

---

17. Continuità del lavoro tra agenti AI

Il progetto sarà sviluppato mediante più sessioni e, potenzialmente, più sistemi AI.

Non voglio perdere informazioni ogni volta che termina il contesto o si esaurisce il limite di utilizzo di un modello.

Mantieni nel repository una documentazione aggiornata che includa:

- visione del progetto;
- architettura;
- specifica del linguaggio;
- specifica delle mosse;
- modello dati della rete;
- decisioni architetturali;
- roadmap;
- attività completate;
- attività in corso;
- problemi aperti;
- test e benchmark;
- istruzioni per la prossima sessione.

Mantieni aggiornato "docs/CONSEGNA_RETE_CLAUDE.md" oppure crea un documento di handoff più generale, utilizzabile da qualsiasi agente.

Valuta l'introduzione di un file "AGENTS.md" contenente le istruzioni permanenti per gli agenti che lavorano sul repository.

Effettua commit incrementali e comprensibili.

Prima di terminare una sessione, lascia sempre il progetto in uno stato dal quale un altro agente possa riprendere il lavoro senza dover ricostruire l'intero contesto.

---

18. Mandato operativo finale

Non voglio ricevere soltanto un'analisi, una lista di idee o un progetto teorico.

Voglio che tu lavori concretamente alla costruzione del sistema.

Assumi un ruolo congiunto di:

- architetto software;
- sviluppatore;
- ricercatore matematico;
- specialista di formalizzazione;
- progettista UI/UX;
- revisore indipendente.

Prendi autonomamente le decisioni tecniche necessarie, documentandole.

Non chiedermi di eseguire manualmente operazioni che puoi effettuare attraverso gli strumenti a tua disposizione.

Non interrompere il lavoro per chiedere conferme su dettagli implementativi ordinari.

Se incontri un limite effettivo, documentalo, individua le alternative e continua sulle componenti indipendenti dal blocco.

Utilizza il contesto disponibile in maniera efficiente, evitando di ripetere analisi già documentate.

La priorità non è aumentare artificialmente il numero di nodi, di formule o di funzionalità dichiarate. È costruire un sistema capace di produrre conoscenza matematica strutturata, verificabile e cumulativa.

MDA non deve essere un'applicazione che mostra una rete matematica. Deve essere un sistema che costruisce, studia e fa evolvere quella rete.

Comincia adesso dalla Fase 0, ricostruisci lo stato effettivo del repository, completa il lavoro precedente e procedi secondo la roadmap, aggiornandola sulla base delle evidenze emerse durante lo sviluppo.

---

## 19. Registro di sviluppo · 14 dicembre 2026

Il mandato precedente rimane valido. Il ramo operativo è [codex/lean-statement-binding](https://github.com/ippopotamoscemo55-alt/MDA/tree/codex/lean-statement-binding). Ogni tappa distingue ciò che è stato verificato dalle condizioni che restano da soddisfare.

### 1. Semantica formale e rappresentazione comune

La base bb1aab9 disponeva di 66 certificati di controesempi finiti e di lemmi sulle mosse. Ora il traduttore e il calcolo JavaScript ricevono la stessa formula validata dal parser MDA/1. Il controllo studio/lean/conformance.js usa le stesse funzioni di traduzione e preparazione del modello dei certificati. Con Lean 4.19 ha verificato 39 formule per 14 modelli fino a tre punti, compreso il vuoto. Un valore di verità invertito deliberatamente è stato respinto.

In studio/lean/Neighborhood.lean i teoremi interior_correct e closure_correct collegano le definizioni per aperti alla semantica per intorni minimi. Le ipotesi sono apertura, appartenenza del punto e minimalità di ciascun intorno. Il secondo teorema usa logica classica. Non si assume che ogni spazio topologico ammetta tali intorni.

Per riprodurre dalla radice con Lean nel PATH eseguire `lean studio/lean/Neighborhood.lean` e `node studio/lean/conformance.js`. Rimangono da provare la rappresentazione degli insiemi mediante maschere, la correttezza degli ambienti delle variabili e l’induzione strutturale sull’intero linguaggio. Il confronto finito da solo non certifica l’interprete.

Prossime dipendenze in ordine di lavoro: portare il corpus nel laboratorio con abbreviazioni eliminabili, poi rendere recuperabile una campagna interrotta confrontandola con una esecuzione continua.

### 2. Corpus strutturato ed estensione conservativa

Dopo 9c886f0, studio/corpus.json diventa la fonte comune per Biblioteca, laboratorio, confronto e verifica Lean. Le 45 schede comprendono le precedenti 29 formule guidate e 16 aggiunte su chiusura, interno, aderenza, frontiera e intorni. Ogni scheda espone identificatore, area, tipo di enunciato, testo italiano, formula e stato bibliografico. Le schede degli operatori esprimono caratterizzazioni o identità. Il laboratorio può usarle come ipotesi o obiettivi. Gli esempi sono calcolati a richiesta sui modelli non vuoti fino a tre punti. INTO diventa la tredicesima radice con formula eseguibile.

Le abbreviazioni @ext, @boundary, @clopen, @isolated, @nbd, @adherent e @limit vengono eliminate dal parser prima dei controlli di tipo. Non introducono variabili legate né richiedono un secondo interprete. I 630 confronti sulle 45 formule sono passati in Lean 4.19 con controllo negativo. Sono stati controllati anche 546 versi previsti delle mosse di primo livello. Si tratta di due test differenti.

Resta aperta la revisione delle fonti. Per compatti, ricoprimenti e continuità fra spazi diversi occorrono domini nuovi. Prima di introdurli definire semantica, regole di tipo e controlli negativi. La prossima tappa riguarda il salvataggio atomico dei risultati con la coda delle ricerche residue e una prova di ripresa dopo la chiusura del browser.

### 3. Persistenza e ripresa delle campagne

Dopo de9f5e7, la modalità Esplorazioni conserva un piano MDA-PLAN/1 con origine, parametri delle ricerche in attesa, scelta M9 e identificativi completati. La versione 2 di IndexedDB mantiene la tabella delle ricerche precedenti. Il risultato di una ricerca e l’avanzamento della coda condividono una transazione. Una revisione impedisce a una scheda con dati superati di avanzare la stessa coda. Sul dispositivo è attiva una sola coda alla volta. Se IndexedDB manca, occorre esportare il JSON prima di uscire.

Il collaudo con Chromium confronta tre esecuzioni della stessa campagna. Una procede senza interruzioni, una riparte dopo la chiusura della pagina e una importa il JSON in un contesto pulito. Le cinque ricerche coincidono per nome, formula, profilo e indice del genitore. L’identificativo della prima ricerca resta invariato alla riapertura. La ripresa avviene fra ricerche. Il singolo calcolo interrotto ricomincia dal primo nodo. La sospensione del browser non garantisce lavoro in background.

### Approfondimento della tappa 1 e consegna

In studio/lean/Masks.lean sono dimostrati otto risultati sulle maschere naturali usate nei certificati, compreso il passo ausiliario per il calcolo dell’interno. La chiusura è caratterizzata mediante intersezione con ogni aperto contenente il punto, sotto le ipotesi esplicite che il punto sia nel dominio e che gli aperti non contengano bit esterni. Questi risultati coprono la semantica matematica delle operazioni Lean. La corrispondenza con l’esecuzione bit a bit del JavaScript resta da dimostrare.

Dalla radice del ramo di sviluppo eseguire:

```sh
python studio/build.py
python -m pytest -q
node --test studio/test*js
python studio/lean/verify_all.py
python studio/check_browser.py
```

Per gli ultimi due comandi impostare LEAN e CHROMIUM se gli eseguibili non sono nelle posizioni predefinite. Il controllo browser richiede Playwright. I file di lavoro che seguono questa specifica si trovano sul ramo di sviluppo.

Priorità alla ripresa del lavoro:

1. Definire in Lean ambienti tipati per punti e insiemi, dimostrare la conservazione del legame fra variabile e quantificatore, quindi procedere per induzione su formule annidate. Includere il dominio vuoto e controlli negativi con scambio di variabili.
2. Collegare ogni scheda alle fonti, distinguendo convenzioni incompatibili. Per estendere il linguaggio introdurre prima le famiglie di sottoinsiemi con semantica e test propri. Le abbreviazioni attuali non rappresentano famiglie arbitrarie.
3. Per la ripresa interna alla singola ricerca serializzare frontiera, firme canoniche, budget e posizioni di derivazione. Confrontare anche le mosse e i certificati prodotti prima e dopo l’interruzione. Verificare su tablet fisico e simulare quota esaurita.

Ogni ulteriore tappa deve documentare il problema affrontato, la modifica, il controllo riproducibile, i limiti e il criterio per chiuderla.

## 20. Quantificatori e famiglie di sottoinsiemi · 14 dicembre 2026

### Semantica dei legami

Il lavoro iniziato con 08acd1e affronta il primo punto della sezione 19. In studio/lean/Binding.lean, il teorema correct dimostra per induzione strutturale che una valutazione booleana con due liste parallele di nomi e valori concorda con una semantica proposizionale ad ambiente funzionale. L’ipotesi atoms richiede che gli atomi siano interpretati correttamente per tutti gli argomenti. La dimostrazione copre i cinque connettivi e i quantificatori su liste finite, anche vuote. Il lemma extend verifica l’aggiornamento dell’ambiente. Il controllo negativo del traduttore sostituisce y con x in una formula quantificata su due punti e richiede il rifiuto della conclusione alterata.

Limite della prova: i simboli atomici sono astratti. Le formule di Binding non sono ancora il risultato di un compilatore dimostrato corretto a partire dall’AST JavaScript. Le prove su maschere e legami vanno composte mediante una semantica tipata dei termini. Non promuovere automaticamente un risultato sperimentale a teorema.

### Famiglie e basi

Il dominio F è la famiglia di tutti i sottoinsiemi di P(X), inclusa la famiglia vuota. (@member A B) richiede un insieme e una famiglia. (@union B) restituisce un insieme. Per n punti il dominio contiene 2^(2^n) famiglie. Il motore limita il campione a tre punti se una delle formule usa F. Il limite si applica anche quando solo l’obiettivo contiene una famiglia.

Le 49 schede includono ora OPEN_UNION, COVER_DEF, COVER_ONE e BASE_CRITERION. TOP e BASE hanno ricevuto due schede eseguibili, per un totale di 15 radici. TOP esplora l’assioma di unione degli aperti, BASE il criterio di base. La proprietà COVER_ONE richiede uno spazio non vuoto nel quale ogni ricoprimento aperto contenga X. Va tenuta distinta dalla compattezza. Tutti gli spazi finiti sono compatti.

In studio/lean/Families.lean è dimostrata l’interpretazione dell’unione tramite enumerazione delle maschere. In studio/lean/Basis.lean il teorema criterion dimostra l’equivalenza dei due criteri di base per famiglie di aperti. Il teorema minimal giustifica il controllo interattivo quando esistono intorni aperti minimi. Il criterio locale e quello per unioni sono equivalenti anche senza tale ipotesi.

### Evidenza riproducibile

Usare i comandi della sezione 19. I test di conformità contano 650 coppie formula-modello, di cui 630 per le 45 formule precedenti e 20 per le quattro nuove sui cinque modelli fino a due punti. Il confronto indipendente fra maschere e insiemi verifica le quattro formule nuove anche fino a tre punti, per 56 confronti. Il test delle mosse controlla 576 previsioni direzionali, con limite di due punti per le varianti con famiglie e di tre per le altre. La distinzione è necessaria perché l’enumerazione delle varianti del criterio di base raggiunge il budget su tre punti. Il laboratorio segnala le valutazioni parziali.

Chromium offline ha riprodotto le 92 ricerche storiche, la campagna storica di 19 e una nuova campagna di 22 ricerche su tutte le radici eseguibili, con 171 righe e 1.810 nodi complessivi. Ripristino e importazione ripetuta sono stati verificati. Il banco di prova comprende 136 test Python e 21 test Node.

### Prossimi passi in ordine

1. Collegare i termini tipati a Binding con un compilatore e dimostrare la premessa atoms per appartenenza, uguaglianza, inclusione e unione di famiglia. Richiedere casi negativi di scambio di variabili dello stesso tipo e di tipi incompatibili.
2. Aggiungere sottofamiglie e un vincolo di cardinalità k per studiare la dimensione minima di un sottoricoprimento. Distinguere il vincolo uniforme dalla compattezza generale. Fornire il ricoprimento concreto che confuta il vincolo.
3. Proseguire la persistenza entro una singola ricerca, includendo il dominio F e il budget residuo nella verifica di compatibilità del salvataggio.

## 21. Comprendere un esperimento · 14 dicembre 2026

Il primo obiettivo è rendere verificabile una modifica prima di avviare campagne estese. La nuova schermata Inizia presenta tre esperimenti guidati. Il primo trasforma “oppure” in “e” nella separazione T₀. Il secondo scambia singoletti chiusi e aperti. Il terzo anticipa la scelta di un intorno nella proprietà di Hausdorff. Le formule mostrate vengono confrontate con quelle prodotte dal motore. I tre commenti matematici sono redazionali. Il campione, le verifiche e i controesempi vengono calcolati a ogni nuova ricerca.

Per le 49 voci si può scegliere il confronto diretto in entrambi i versi. Un controesempio confermato apre la spiegazione delle istanze universali che falliscono. Quando un esistenziale fallisce il programma riporta quante possibilità ha escluso, senza scegliere arbitrariamente un testimone. La rete conserva l’origine e la variante. I confronti diretti non sono registrati come modifiche fra le due definizioni.

Controlli da ripetere con studio/check_browser.py: tre percorsi, confronto T₂ ⇒ T₁, inversione della domanda, riapertura di una ricerca, passaggio al laboratorio, navigazione della Biblioteca e recupero dei due archivi. La verifica su un tablet fisico resta aperta.

Il passo seguente è ridurre il lavoro perso quando una campagna viene interrotta entro una singola ricerca. Conservare anche i budget del verificatore, la frontiera e gli archi. Il ripristino deve riprodurre le stesse righe e le stesse proposte con e senza pausa.

## 22. Ripresa entro una ricerca · 14 dicembre 2026

La sezione 21 è stata pubblicata nel commit 39a2b6f. Per le campagne automatiche il motore offre ora punti di ripresa MDA-SEARCH/1. Registra la prima formula e poi ogni quattro formule, quando resta lavoro. In memoria locale conserva la coda dei termini, l’indice successivo, i profili, gli archi, i risultati già verificati, il costo accumulato, la configurazione e il budget del secondo verificatore. Ricostruisce le chiavi canoniche dai termini. Il processo di calcolo attende il salvataggio prima del blocco successivo.

In caso di pausa esplicita il processo raggiunge un punto di salvataggio o conclude la ricerca. Dopo una chiusura improvvisa può ripetere il blocco non ancora salvato. L’archivio JSON conserva la posizione e la configurazione. Il destinatario ricalcola il prefisso per evitare di accettare risultati esterni come prove. Il laboratorio singolo non ha ancora la stessa modalità di ripresa.

Controlli: studio/test_resume.js confronta gli eventi completi attraversando 60 interruzioni sulle 19 ricerche storiche, più casi con famiglie, riduzione canonica e generatori ricorsivi. studio/check_browser.py interrompe la prima ricerca prima della conclusione, quindi verifica la ripresa locale e quella da JSON. Entrambe riproducono le firme della campagna continua. Occorre ancora collaudare un’interruzione durante la scrittura su un tablet fisico e una quota locale esaurita.

La priorità di interfaccia successiva è far scegliere quali varianti approfondire mostrando prima le differenze verificate, conservando l’accesso agli altri rami e rendendo comprensibile la provenienza di ogni modifica.

## 23. Quali varianti esaminare · 14 dicembre 2026

Il commit 3d0195e introduce la ripresa descritta nella sezione 22. In questa iterazione, «Continua dalla variante» e «Riparti da qui» conservano il riferimento al nodo e, dopo una lezione o un confronto puntuale, ricostruiscono le regole applicabili alla nuova formula. Si esplora un livello, con un massimo di 50 formule modificabile nel laboratorio. Il cambio di esperimento rimuove dalla vista i risultati precedenti senza cancellare l’archivio.

Alla fine della ricerca «Da esaminare» propone al massimo tre varianti. Richiede profili completi e distinti da quello iniziale, esclude i disaccordi e richiede un controesempio confermato per almeno una direzione rispetto all’obiettivo, che di norma coincide con la partenza. Privilegia profili non costanti, due direzioni confutate, percorsi brevi e infine l’ordine di generazione. A parità di profilo conserva il primo candidato in graduatoria. «Tutti» ripristina l’elenco. Questa selezione non misura la novità matematica e non interviene sulla generazione.

Nel laboratorio delle famiglie si può ora cercare e applicare un sottoricoprimento di cardinalità minima, poi annullare la riduzione. Sul discreto a tre punti si prendano i tre singoletti e X. Basta X per coprire lo spazio, ma la famiglia ridotta non genera la topologia discreta come base. La procedura esamina tutte le sottofamiglie nel dominio di zero, uno, due o tre punti. L’interfaccia propone gli spazi non vuoti.

studio/test_choices.js controlla la graduatoria e confronta il calcolo con una seconda enumerazione per punti su 2.358 coppie di modello e famiglia. In studio/lean/Families.lean, optimal dimostra appartenenza e costo minimo per la scansione di una lista con candidato iniziale. Resta da collegare la generazione dei candidati e la cardinalità delle maschere al programma eseguito. La prossima estensione del linguaggio dovrà esprimere inclusione tra famiglie e vincoli di cardinalità, includendo il caso vuoto. Prima di ampliare la ricerca autonoma occorre misurare quanti profili e controesempi distinti trovi a parità di budget rispetto all’esplorazione per livelli.

## 24. Ricerca per profili e priorità dei controesempi · 14 dicembre 2026

La strategia facoltativa profiles-v1 mantiene la profondità crescente. A livello concluso ordina i genitori dando precedenza a un rappresentante per profilo completo non costante, poi ai profili costanti, alle ripetizioni e ai risultati parziali. Alterna i genitori dopo ogni figlio nuovo. Conserva le relazioni e la posizione di ripresa. Il laboratorio e le campagne mantengono la strategia storica come scelta iniziale.

Con node studio/benchmark_profiles.js si confrontano i medesimi limiti per ogni coppia di ricerche. Sulle 49 formule del corpus, profondità 3, 30 nodi e fino a 3 punti, le somme dei conteggi distinti per ricerca sono 335 contro 340 profili e 214 contro 214 spazi testimoni confermati. Cinque ricerche migliorano per numero di profili, 44 sono pari. Le 19 configurazioni storiche producono 34 profili e 20 spazi testimoni per entrambe le strategie. Si contano gli spazi restituiti dal motore, non tutte le possibili confutazioni. Il costo in visite non è identico. Il vantaggio osservato non giustifica ancora un cambio della modalità iniziale.

## 25. Verifica locale e primo modello infinito · 14 dicembre 2026

In modalità server, aprendo un risultato supportato Studio invia a /api/lean le formule, il tipo di controllo e, quando necessario, il modello finito. Il server rigenera il certificato tramite lean/emit.js, esegue Lean in una directory temporanea e verifica la presenza del teorema atteso. I controlli sono serializzati, con scadenza e cache in memoria di 128 esiti per sorgente, eseguibile, versione e teorema. Il browser confronta SHA-256 prima di attribuire la verifica. Il documento autonomo esporta i file senza compilare. Il test studio/check_local_lean.py attraversa il browser, HTTP, Node e Lean con tre tipi di certificato, controlli negativi e riuso della cache.

- MDAWitness.certificate controlla gli aperti e le due valutazioni di un singolo modello. Rimane da provare che la traduzione di ogni operatore preservi la semantica della formula di partenza.
- general verifica la validità booleana per tutte le assegnazioni di al massimo nove atomi. La scomposizione in atomi resta affidata al traduttore. Un quantificatore interno a un atomo non è eliminato.
- MDA.Cofinite.correct dimostra per induzione la correttezza dell’interprete Lean per quattro proprietà e quattro connettivi su ℕ. Un aperto è vuoto oppure contiene una coda. Il modulo dimostra gli assiomi topologici, T₁ e la negazione di T₂. Il certificato experiment richiede che entrambe le formule serializzate da Lean coincidano con i testi canonici MDA. Le campagne segnalano le separazioni e saltano le riparazioni già confutate da questo modello. Nessuna conclusione per formule estranee al frammento.

Il precedente esplicito per T₁ senza T₂ è l’esercizio 2.25 delle [dispense di topologia IIT Guwahati](https://www.iitg.ac.in/rksri/MA549%20Topology%20lecture%20notes%202023.pdf#page=16). Il caso della discrezione ne è conseguenza. La classificazione è curata manualmente. Le risposte Crossref restano riferimenti da leggere.

Prossimo passo verso la corrispondenza generale. Introdurre una sintassi tipata condivisa con legami espliciti, interpretarla su spazi arbitrari e dimostrare la conservazione per costruttore. Collegare la codifica finita e i modelli simbolici a tale semantica. Generare obblighi e prove di regressione dalla stessa tabella degli operatori. Usare il nucleo Lean per ricontrollare i risultati, evitando che un errore di JavaScript possa cambiare silenziosamente l’enunciato. Una prova dell’intero runtime JavaScript resta distinta da questa architettura.

## 26. Audit tecnico del 14 dicembre 2026

Questa sezione aggiorna la valutazione delle sezioni 19–25. I numeri delle prove precedenti restano dati storici. Il codice di riferimento è sul ramo [codex/lean-statement-binding](https://github.com/ippopotamoscemo55-alt/MDA/tree/codex/lean-statement-binding). Il ramo master riceve la specifica e può avere un’applicazione diversa.

### 26.1 Obiettivo e criterio di completamento

Per ogni sorgente ammesso, modello ammesso e ambiente ben tipato, se il valutatore JavaScript termina con un booleano, quel valore deve coincidere con il valore dell’enunciato matematico corrispondente. L’esaurimento del budget è un terzo esito operativo. Non equivale a falso. Per una pretesa di completezza occorre inoltre caratterizzare quando l’esecuzione produce necessariamente una risposta. La correttezza di una ricerca limitata non implica che l’assenza di un controesempio dimostri l’implicazione generale.

**Giudizio complessivo.** La corrispondenza universale fra il programma JavaScript eseguito e la semantica matematica resta aperta. Il nuovo nucleo verifica nel linguaggio di Lean le formule su domini finiti codificati. Il salto ancora necessario riguarda il passaggio dal programma reale a quella rappresentazione e la sua interpretazione su strutture matematiche astratte.

| Componente | Evidenza acquisita | Rischio residuo |
|---|---|---|
| Formule e tipi | Lean distingue termini insiemistici, predicati, formule e cinque domini di quantificazione. Controlla chiusura, tipi dei nomi e assenza di ridefinizioni attive | Il parser, le macro, le grammatiche e la normalizzazione originari sono in JavaScript |
| Certificati finiti | Il teorema vincola modello, entrambi gli alberi, entrambi i testi canonici e direzione | L’input precedente all’espansione resta esterno al teorema |
| Semantica su maschere | Prove per induzione su formule e termini. Le operazioni usano naturali in Lean | JavaScript utilizza operazioni bit a bit a 32 bit. Aumentare il limite senza cambiare rappresentazione è rischioso |
| Modello cofinito | Prova simbolica su ℕ con quattro proprietà e quattro connettivi | Una sola interpretazione infinita. Il riconoscimento dipende dai testi canonici |
| Tautologie | Tutte le assegnazioni di al massimo nove atomi | La scelta degli atomi e la loro traduzione sono affidate a JavaScript |
| Ricerca autonoma | Confronto a budget di nodi fissato, strategia opzionale e ripresa controllata | Il beneficio di cinque profili aggiuntivi non dimostra un aumento delle scoperte. Servono casi esterni al corpus e costi comparabili |
| Novità | Un precedente curato e ricerca bibliografica per parole chiave | Nessuna verifica sistematica di equivalenza, ipotesi o priorità storica. Vietato dedurre novità da una ricerca vuota |
| Interfaccia e persistenza | Test del servizio locale, documento offline, ripresa da archivio e stato locale | Mancano test su tablet fisico e quota esaurita. Il server verifica i risultati aperti, non ogni nodo generato |

### 26.2 Correzioni al lavoro precedente

1. Il vecchio certificato riportava premessa e conclusione in due commenti. Una modifica del commento lasciava valida la prova. Ora il generatore produce due alberi espliciti e Lean esige l’uguaglianza con le due stringhe canoniche. Alterare il testo mantenendo invariato l’albero fa fallire la compilazione. Il modello è una costante esplicita nel certificato.
2. Binding.correct ipotizzava la correttezza dei predicati. Il nuovo Core.correct dimostra il caso di ciascuno degli otto predicati della rappresentazione finita tramite Atom.correct. Non si trasferisce automaticamente alle altre implementazioni dell’interprete.
3. I 650 confronti storici riguardavano il vecchio traduttore diretto e omettevano 36 casi di famiglie su tre punti. La nuova verifica usa il valutatore effettivo di engine.js e Core.lean per tutte le 49 formule sui 14 modelli fino a tre punti, inclusi lo spazio vuoto e i 36 casi prima omessi. Sono 686 confronti, con sovrapposizione ai precedenti. Il confronto usa #eval per misurare la concordanza e non è una dimostrazione per ogni input.
4. Le 66 esportazioni sono casi di una campagna di riferimento, con possibili ripetizioni. Non vanno presentate come 66 risultati matematici indipendenti. La revisione modifica i sorgenti e richiede nuove impronte. Il servizio verifica il teorema previsto e il browser confronta il digest.
5. Il mancato completamento di Lean lascia il risultato non verificato. L’etichetta di verifica indica la portata del singolo teorema. Un controllo della topologia codificata rimane distinto dalla costruzione di un oggetto TopologicalSpace di Mathlib.

## 27. Nucleo formale finito e piano di collegamento

### 27.1 Risultati dimostrati

- In studio/lean/Core.lean, Formula.run esegue il calcolo booleano. Formula.holds esprime una proposizione sui domini codificati. Per ogni spazio codificato m, ambiente e e formula f, MDA.Core.correct dimostra che il primo restituisce vero se e solo se vale la seconda. I termini insiemistici sono condivisi.
- MDA.Core.refute usa tale equivalenza per certificare una premessa vera e una conclusione falsa. Richiede validità della topologia codificata, controllo degli ambiti e dei tipi, uguaglianza di entrambi i testi e risultati delle valutazioni. L’enunciato menziona direttamente gli alberi premise e conclusion.
- In studio/lean/Extensional.lean, MDA.Core.on_space dimostra, per ogni modello che supera Space.valid, ambiente, termine e punto del supporto, che il bit del termine valutato coincide con l’appartenenza descritta da Term.denote. Quest’ultima definisce interno mediante esistenza di un aperto e chiusura mediante intersezione con ogni intorno aperto. La prova usa Masks e Families. È un teorema separato dal singolo certificato esportato.
- Si quantifica su tutte le dimensioni finite nella prova Lean. Il motore attuale conserva i limiti di cinque punti e tre punti per le famiglie. I risultati non autorizzano a estendere tali limiti senza controllare il formato e il costo.

### 27.2 Ordine delle attività e criteri di accettazione

| Priorità | Lavoro | Evidenza richiesta |
|---|---|---|
| P0.1 | Definire un interprete con punti di un tipo arbitrario, insiemi come predicati, famiglie come predicati su insiemi e topologia esplicita | Gli stessi alberi esprimono le definizioni su Fin n e su ℕ. La semantica infinita non enumera il dominio |
| P0.2 | Collegare i domini codificati a Fin n, sottoinsiemi, aperti, chiusi e famiglie | Prove di copertura, correttezza e assenza di bit estranei per ambienti ben tipati. Trasferire on_space ai predicati e poi a ogni formula |
| P0.3 | Collegare il valutatore eseguito alla specifica | Formalizzare il sottoinsieme effettivo di JavaScript oppure sostituire il percorso autorevole con un valutatore derivato dal nucleo verificato. Nel secondo caso dichiarare separatamente il JavaScript residuo, senza attribuirgli una prova inesistente |
| P0.4 | Dimostrare la conservazione nei passaggi dalla sorgente all’albero | Parser, macro, sostituzioni senza cattura, rinomina e identificazione dei duplicati. Verificare anche la direzione dell’implicazione e la rappresentazione del modello importato |
| P1 | Ridurre il costo delle prove | Compilare il nucleo condiviso una volta per versione e misurare la latenza su una campagna, conservando certificati autonomi riproducibili |
| P1 | Verificare la ricerca e la novità su un insieme di problemi indipendente | Registrare costo, problemi risolti, precedenti letti, equivalenze dimostrate, risultati inconcludenti ed errori |

### 27.3 Riproducibilità

Eseguire dalla radice con Node, Python e Lean 4.19.0. LEAN e CHROMIUM possono indicare percorsi assoluti. Usare il controllo mirato quando cambia un solo livello.

| Comando | Scopo |
|---|---|
| `node studio/lean/core_conformance.js` | 49 testi e controlli di ambito, 686 confronti e tre casi mal tipati o aperti |
| `python studio/lean/verify_all.py` | Moduli formali, due verifiche differenziali, compilazione dei certificati e controlli negativi |
| `python studio/lean/check.py --lean lean --save` | Rigenerare le ricevute solo dopo una modifica intenzionale ai certificati |
| `python studio/build.py` | Ricostruire il documento e verificare la coerenza delle impronte, senza compilare Lean |
| `python studio/check_local_lean.py` | Verificare il percorso browser, servizio locale e compilatore |
| `python studio/check_browser.py` | Controllare il documento offline, la rete e la ripresa |

## 28. Semantica su spazi arbitrari e avanzamento P0.2 · 14 dicembre 2026

**P0.1 implementata per la sintassi Core dopo l’espansione.** General.lean assegna agli alberi esistenti un significato proposizionale su qualsiasi MDA.Space X. Punti, sottoinsiemi e famiglie sono rispettivamente elementi di X, predicati su X e predicati sui sottoinsiemi. O e C restringono la quantificazione con le condizioni di apertura e chiusura. Un ambiente iniziale privo di punti assegnati evita di postulare un abitante di X. La semantica comprende il caso vuoto e non esegue un’enumerazione dell’infinito. Non fornisce un algoritmo decisionale per ogni formula su X.

**Risultati.** Lean collega le formule T₁, T₂ e discrezione alle rispettive definizioni matematiche. MDA.General.separation dimostra T₂ ⇒ T₁ per ogni spazio. MDA.General.infinite_counterexample interpreta i medesimi alberi sulla topologia cofinita di ℕ e dimostra T₁ insieme alle negazioni di T₂ e della discrezione. Il modello su ℕ confuta il verso inverso. Le proposizioni openUnion_valid, coverDef_valid e basis_valid dimostrano l’apertura delle unioni di aperti, la caratterizzazione puntuale dei ricoprimenti e l’equivalenza tra raffinamento locale ed espressione di ogni aperto come unione di una sottofamiglia. Per il criterio di base si assume che i membri della famiglia siano aperti.

**Uso.** La biblioteca offre le prove generali per le tre formule sulle famiglie. Il confronto guidato T₂ ⇒ T₁ offre la prova di separazione. Il file autonomo esporta una prova completa. Il servizio locale ricostruisce e controlla MDA.General.selected. Il generatore verifica mediante uguaglianze Lean i testi canonici di sei voci del corpus. La selezione avviene fra teoremi già dimostrati. Una formula non riconosciuta non ottiene la stessa certificazione.

**P0.2 parziale.** In Encoding.lean, per ogni naturale n incluso zero, la decodifica da Fin (2^n) ai predicati su Fin n è suriettiva e iniettiva. Anche le famiglie hanno una rappresentazione unica in Fin (2^(2^n)). Il teorema union_transfer collega l’accumulazione dell’unione su maschere all’appartenenza all’unione della famiglia decodificata. Il verso di codifica usa scelta classica per la dimostrazione. Non amplia il limite numerico di JavaScript.

**Prossima condizione di accettazione.** Costruire da Space.valid una topologia su Fin n dimostrando l’equivalenza fra aperti astratti e codificati, poi i chiusi. Trasferire le assegnazioni ben tipate, tutti i termini, gli atomi e i quantificatori fino a ottenere l’equivalenza fra Core.Formula.run e General.satisfies per formule chiuse. La prova riguarderà ancora due interpretazioni Lean. Il collegamento all’esecuzione JavaScript e la correttezza del passaggio dal testo grezzo restano P0.3 e P0.4.

## 29. Coordinamento tra Claude e Codex

Il [messaggio di ripresa](https://github.com/ippopotamoscemo55-alt/MDA/blob/codex/lean-statement-binding/docs/STUDIO_CLAUDE.md) è condiviso. AGENTS.md e CLAUDE.md indirizzano allo stesso obiettivo. A ogni modifica sostanziale del codice, delle priorità, dei risultati formali o delle procedure, aggiornare contestualmente la consegna e questa specifica. Conservare la cronologia dei risultati e distinguere i piani dalle verifiche eseguite. Quando una tappa è conclusa indicare la successiva con un criterio verificabile. Il repository è il mezzo di coordinamento. Le sessioni già aperte devono acquisire gli aggiornamenti prima di lavorare sullo stesso codice.

## 30. P0.2 conclusa per le formule chiuse di Core · 14 dicembre 2026

Il modulo [Transfer.lean](https://github.com/ippopotamoscemo55-alt/MDA/blob/codex/lean-statement-binding/studio/lean/Transfer.lean) collega l’interprete booleano finito di Core alla semantica generale della sezione 28. Per ogni modello codificato m con prova h di Space.valid e ogni formula f con controllo di tipi e ambiti superato nell’ambiente vuoto, MDA.Transfer.transfer stabilisce

```lean
f.run m (fun _ => 0) = true ↔ General.satisfies (space m h) f
```

La prova è uniforme nella cardinalità finita, compreso zero. Non richiede che esista un punto scelto nell’insieme di partenza. La struttura di destinazione è MDA.Space (Fin m.n), definita nel progetto. La dimostrazione non ipotizza la disponibilità di Mathlib.

### Costruzione e dipendenze

1. Gli aperti sono i predicati ottenuti decodificando gli elementi della lista di aperti. Per un’unione arbitraria si selezionano dalla lista finita i codici dei membri della famiglia. L’induzione sulla lista usa il vuoto e la chiusura per unioni binarie. Anche una famiglia vuota è ammessa.
2. Rep impone che non vi siano bit esterni al supporto e che il predicato decodificato coincida con quello richiesto. I lemmi op e closed identificano aperti e chiusi. Il teorema domains prova in entrambi i versi la copertura di punti, parti, aperti, chiusi e famiglie.
3. Agree mette in relazione i due ambienti. changeEnv conserva l’accordo all’introduzione di una variabile. terms, atoms e formulas trasferiscono rispettivamente i termini, gli otto predicati e le formule composte. Il teorema finale usa anche Core.correct.
4. countermodel trasforma un certificato Core.Refuted in una topologia con premessa vera e conclusione falsa, conservando i due testi canonici. reject ne deduce la negazione dell’implicazione universale su tutti gli spazi di tipo Type. La conclusione non afferma che l’implicazione sia falsa in ogni spazio.

### Utilizzo e verifiche

Nel pannello di verifica di un controesempio confermato, aprire «Perché questo esempio confuta la regola generale». Il server locale ricostruisce e controlla MDAWitness.refutation. Il documento autonomo esporta una prova completa in un unico file. Il certificato breve rimane invariato. Il percorso esteso si attiva su richiesta per contenere il costo.

Il comando python studio/lean/verify_all.py compila Transfer.lean con le dipendenze in una cartella temporanea e applica reject ai 66 certificati di riferimento, riutilizzando il modulo compilato. Sono 66 casi di verifica, con ripetizioni. Il test locale controlla anche l’esito e l’impronta della prova completa nell’interfaccia. Lean 4.19.0 riporta propext, Classical.choice e Quot.sound per il teorema di trasferimento.

### Prossimo obiettivo P0.3

Entrambi i lati di transfer sono scritti in Lean. L’equivalenza con il codice JavaScript reale è ancora aperta. Per avvicinarsi all’obiettivo introdurre un percorso che possa verificare anche una valutazione singola vera o falsa, indipendentemente dalla presenza di un controesempio a un’implicazione. Vincolare nel teorema l’albero, il testo canonico, il modello e il valore dichiarato. Una risposta parziale o un timeout deve restare indeterminato. Controlli negativi necessari includono inversione del valore, alterazione del testo e modifica del modello rispetto alla richiesta.

Questa verifica per istanza non esaurisce P0.3. Per dichiarare la corrispondenza universale bisogna ancora giustificare la semantica del programma eseguito, inclusi interi a 32 bit, ambienti mutabili, valutazione con cortocircuito e budget. L’alternativa architetturale è delegare la decisione autorevole al nucleo verificato, dichiarando esplicitamente le parti residue e la catena di fiducia. P0.4 resta aperta per il passaggio dalla sorgente grezza all’albero.

## 31. P0.3 in corso · controllo di un singolo esito e semantica del budget

### 31.1 Quale affermazione viene controllata

La voce «Controlla la formula su un singolo spazio» si trova nella scheda di verifica del Laboratorio. Legge il bit registrato nella ricerca conclusa. Ricalcolarlo al momento del clic potrebbe nascondere una discordanza. Il pannello mostra la topologia selezionata, consente l’esportazione offline e offre il controllo locale su richiesta. Il valore indeterminato non produce una dichiarazione booleana. La mancanza di Lean, un tempo esaurito o una prova respinta non autorizzano a invertire il valore.

In studio/lean/Decision.lean, Claim specifica numero di punti, lista ordinata delle maschere degli aperti, testo canonico e valore dichiarato. Il servizio controlla che l’indice di catalogo richiesto corrisponda ai dati del modello e rigenera il sorgente. Lean lega la dichiarazione al modello e all’albero con un controllo indipendente del testo, degli ambiti, dei tipi e di Space.valid. Il teorema MDAResult.result del file esportato conclude Exact per quella specifica istanza. La lista è confrontata nell’ordine indicato. Non è un confronto a meno di omeomorfismo.

- Decision.correct dimostra che l’accettazione equivale a Exact. In particolare un certificato con valore falso dimostra che la formula non vale sul modello selezionato.
- Decision.unique dimostra che, fissati modello e albero, due dichiarazioni accettate coincidono in ogni campo.
- Decision.accepted caratterizza l’accettazione in presenza di dati opzionali. L’assenza di un risultato non è un esito falso della formula.
- DecisionChecks.lean verifica il caso vuoto, una topologia invalida, una variabile libera e modifiche al valore, al numero di punti, al testo e agli aperti. Il controllo dello scambio dei modelli usa due spazi sui quali la formula ha lo stesso valore.

### 31.2 Costo e arresto anticipato

In studio/lean/Budget.lean, Program descrive pagamenti di visite, diramazioni e risultati. La compilazione di una formula riproduce l’ordine dei connettivi e il cortocircuito dei quantificatori su liste. Gli atomi usano l’interprete Core e addebitano il costo dei loro nodi. Il tempo di esecuzione fisico e le risorse del compilatore Lean non sono espressi in queste unità.

Il teorema exact_cost caratterizza il risultato e il residuo in funzione del costo del ramo effettivamente seguito. compile_correct collega il valore del programma alla valutazione Core. sound stabilisce per ogni formula chiusa ben tipata, su un modello valido, che una risposta conclusiva coincide con General.satisfies e che il budget residuo più le visite effettuate è il budget iniziale. exhausted caratterizza l’assenza di risultato per insufficienza di visite. Il caso del dominio F oltre tre punti resta un limite operativo separato del motore JavaScript.

### 31.3 Evidenze e lacune

Il controllo differenziale studio/lean/budget_conformance.js confronta il codice JavaScript di produzione con execute. Per ogni caso si misura il costo c in JavaScript e si prova il comportamento a c−1, c e c+1 in entrambi gli interpreti. Le 686 coppie del corpus fino a tre punti sono integrate da sette formule su quattro modelli, discreto e indiscreto di quattro e cinque punti. I 714 casi danno 2.142 confronti di soglia, inclusi esito e budget residuo quando il calcolo termina. Sono test differenziali, non una dimostrazione per ogni programma JavaScript. Il controllo mirato ampliato è stato eseguito separatamente dopo la prima prova sulle 686 coppie. Il comando complessivo python studio/lean/verify_all.py lo include.

Il test studio/check_local_lean.py attraversa il browser e il server per un caso vero e uno falso, simula un profilo parziale e un timeout del verificatore, controlla il rifiuto di un bit invertito e di un modello non coerente con l’indice. L’indice e la provenienza storica dell’esecuzione restano esterni alla prova Lean. La prova certifica il contenuto matematico della dichiarazione, non chi l’abbia prodotta.

**P0.3 rimane aperta.** Il prossimo obbligo riguarda gli ambienti mutabili. engine.decide riutilizza una Map fra iterazioni e rami mentre Core.bind estende un ambiente funzionale. Dimostrare che ogni scrittura su nomi locali lascia invariati i legami che un ramo successivo può leggere, anche in caso di riuso del nome in ambiti disgiunti, dominio vuoto e arresto anticipato. Seguiranno le operazioni bit a bit a 32 bit, la costruzione dei modelli e il collegamento al programma eseguito. P0.4 riguarda ancora la traduzione dalla sorgente grezza. La prova del modello di costo non sostituisce nessuno di questi passaggi.

## 32. P0.3 · ambiente mutabile di engine.decide dimostrato · 14 dicembre 2026 (Claude)

**Risultato.** studio/lean/Mutable.lean modella la valutazione di `engine.decide` con un solo ambiente che scorre lungo il calcolo: ogni quantificatore scrive il proprio nome, non ripristina il legame precedente né a fine ciclo né all'arresto anticipato; `and`, `or` e `imp` valutano a cortocircuito, `iff` valuta entrambi i lati. Il teorema `MDA.Mutable.exec_correct` dimostra, per ogni formula con `Formula.ok s` e ogni coppia di ambienti che coincidono sui nomi attivi in `s`, che il valore di `exec` è `Formula.run` (ambiente funzionale di `Core.bind`) e che lo stato finale non ha modificato alcun nome attivo. `decide_closed` specializza alle formule chiuse partendo da un ambiente qualsiasi. Sono coperti dominio vuoto, arresto anticipato e nomi riusati in rami disgiunti. Assiomi: propext, Quot.sound.

**Perché il mancato ripristino è sicuro.** `Formula.ok` vieta di quantificare su un nome già attivo. Quindi un nome scritto da un ciclo concluso non è attivo nell'ambito che prosegue, e un ramo che lo riusa lo riscrive prima di leggerlo.

**Controllo negativo.** `shadowed` = ∀y ∃x ((∀x x = x) ∧ x = y) su due punti: `shadowed_rejected` (il controllo degli ambiti la rifiuta), `shadowed_functional` (vale true) e `shadowed_mutable` (il valutatore mutabile dà false) sono dimostrati con `decide`. Il JavaScript reale dà lo stesso false e `validate` la rifiuta: test studio/test_mutable.js.

**Comandi eseguiti** con Lean 4.19.0 (binario ufficiale, x86_64 Linux): `python studio/lean/verify_all.py` (ora include Mutable, tutti i moduli e i 66 certificati superati, controllo negativo respinto), `node --test studio/test*js` (29 test), `python -m pytest -q` (136 test, 5 sottotest).

**Limiti.** `exec` è una traduzione manuale di `decide`, non estratta dal codice: la corrispondenza riga per riga va riletta a ogni modifica di engine.js. Il budget resta in Budget.lean e non è combinato con lo stato mutabile in un solo modello. Restano aperti per P0.3 le operazioni bit a bit a 32 bit, la costruzione dei modelli (`model(m)`: interior, O, C, F, unions) e il collegamento fra `validate` di JavaScript e `Formula.ok` di Lean, su cui questo teorema si appoggia. P0.4 invariata.

**Primo problema aperto.** Dimostrare che `validate` accetta solo alberi la cui traduzione soddisfa `Formula.ok` nell'ambito vuoto (oggi verificato solo sui 49 testi e tre casi negativi di core_conformance.js), poi la costruzione di `model(m)` rispetto a `Space.domain` e `Space.inside`.

## 33. Controllo Lean con Mathlib su GitHub Actions

Il flusso `.github/workflows/lean.yml` installa Lean 4.19.0 con elan e scarica Mathlib v4.19.0 precompilata (`lean/lakefile.toml`, stessa versione di Lean usata in `studio/lean`). Poi esegue `python3 -m mda.verification.lean_ci`, che legge il database in sola lettura e prova ogni congettura con forma supportata. Prima tenta `infer_instance`, l'unica tattica che `verify_proof` accetta in automatico. Per #39 c'è anche una prova manuale (`hs.isClosedEmbedding_subtypeVal.normalSpace`). Ogni tentativo stampa `#print axioms` e viene accettato solo se gli assiomi sono un sottoinsieme di propext, Classical.choice e Quot.sound. Il banco è valido solo se T2 => T1 compila e T1 => T2 fallisce. Il rapporto `lean-report.json` è un artefatto del job. Nessuno stato viene promosso: la promozione resta una decisione separata, da registrare con `mda lean ID --file` dove Lean e Mathlib sono disponibili.

Verificato in locale: 138 test pytest, inclusi due test del rapporto con Lean simulato.

Prima esecuzione reale: run 49241898231 su bbd000b, 14 dicembre 2026, conclusa con successo. Banco valido: T2 => T1 compila, T1 => T2 fallisce. Esiti con Lean 4.19.0 e Mathlib v4.19.0, assiomi entro propext, Classical.choice e Quot.sound:

- compilate con `infer_instance`, nel sottoinsieme automatico: #32 (T2, somma disgiunta), #45, #46, #47 (discreto, sottospazi), #49 (discreto, prodotto), #50 (discreto, somma disgiunta);
- compilata con prova manuale, da rivedere: #39 (normale, sottospazio chiuso) con `hs.isClosedEmbedding_subtypeVal.normalSpace`;
- non risolte da queste tattiche: #25, #29, #36, #41 (somme disgiunte T0, T1, regolare, normale) e #48 (discreto, quoziente);
- escluse dal generatore: #51-55 (indiscreto, classe non supportata).

Gli stati nel database non sono cambiati. Gli esiti vengono dal registro del job; l'artefatto JSON richiede un accesso autenticato e non è stato scaricato qui.

**Primo problema aperto:** decidere se promuovere a proved i sei casi automatici e #39 dopo revisione, registrando la prova con `mda lean ID --file` in un ambiente con Mathlib; poi scrivere prove manuali per le somme disgiunte #25, #29, #36, #41 e il quoziente #48.

## 34. P0.3 · validate, tabelle di model(m) e operazioni a 32 bit

**Validate.lean.** `check` riproduce il controllo di tipo di `validate` in engine.js, senza generatori e senza i limiti di dimensione (180 nodi, profondità 32, dieci quantificatori, forma del nome legato). Quei limiti rendono `validate` solo più restrittivo. `formula` e `term` riproducono `certificate.syntax`. Teorema `formula_ok`: se `check` accetta un albero come proposizione in uno scope, la traduzione esiste e soddisfa `Formula.ok` nello stesso scope. `validate_ok` è il caso dello scope vuoto. Assiomi: propext, Quot.sound.

`validate_conformance.js` confronta il modello con il `validate` reale:
- 450 alberi accettati (49 dal corpus, gli altri da un generatore tipato con mutazioni). Per ciascuno `check` dà proposizione e `Formula.text` della traduzione coincide con `print`.
- 900 alberi rifiutati da `validate`, tutti rifiutati anche dal modello. Altri 229 alberi rifiutati solo per i limiti di dimensione sono contati a parte.
- Controlli negativi nel kernel: nome riusato sotto quantificatore e variabile libera.

Il confronto di massa usa `#eval` e non è una prova nel kernel.

**Tables.lean.** `Tables` contiene le tabelle che `model(m)` esporta: interno di ogni sottoinsieme, aperti, chiusi, famiglie e unioni. `Tables.sound` le confronta in modo decidibile con `Core.Space`. `execT` è il valutatore mutabile di `decide` con letture da tabella; LIMIT sulle famiglie oltre tre punti diventa `none`. Teorema `execT_correct`: con tabelle valide, ogni esito booleano coincide con `Mutable.exec`. `decideT_closed` lo porta a `Core.run` per le formule chiuse ben tipate. Assiomi: propext, Quot.sound. `tables_conformance.js` esporta le tabelle dei 186 spazi di spaces.json e verifica `sound` con `decide` nel kernel (circa 50 secondi).

**Bits.lean.** Le operazioni `&`, `|`, `^`, `~` e `<<` di JavaScript sono modellate con `Int32` di Lean e `.toInt` come Number risultante. Negli intervalli effettivi coincidono con le operazioni su `Nat` di `Tables`, verificato con `decide` su tutti i casi:
- punti < 5 e insiemi < 32;
- con le famiglie, insiemi < 8 e famiglie < 256.

Controllo negativo: `1 << 32` vale 1.

Comandi provati con Lean 4.19.0: compilazione dei tre moduli, `node validate_conformance.js`, `node tables_conformance.js`, `node --test studio/test*js` (29 test superati), `python3 -m pytest -q` (138 test superati).

Limiti:
- `execT` e `check` restano traduzioni manuali di `decide` e `validate`. I test di conformità le confrontano con il codice, ma non lo dimostrano.
- I generatori di grammatica non sono modellati.
- L'uguaglianza fra Number di JavaScript e `Int32.toInt` resta un'ipotesi sulla semantica ECMAScript.

Il budget è composto nella sezione 35.

## 35. P0.4 · parser e composizione con il budget

**Parse.lean.** Il parser di `parse` è modellato sui token come discesa ricorsiva con contatore di passi. Teorema `parse_toks`: sugli alberi ben formati il parser ricostruisce l'albero dai token di `print`. Un albero è ben formato se ha simboli ammessi e liste non vuote con un simbolo in testa. Ne segue `toks_injective`.

**Lex.lean.** `lex` riproduce l'espressione regolare `/[^\s()]+|[()]/g` e `printC` riproduce `print`. Teorema `lex_print`: se i simboli sono non vuoti e privi di spazi e parentesi, `lex (printC t)` coincide con i token di `t`. Seguono due conseguenze:
- `parse_print`: il parser ricostruisce l'albero dal testo stampato;
- `print_injective`: testo stampato uguale implica albero uguale.

Il `Formula.text` usato nei certificati identifica quindi un solo albero. Assiomi: propext, Quot.sound.

`parse_conformance.js` lavora su 58 alberi: corpus, notazioni espanse e famiglie. Verifica che `parse(print(t))` sia uguale a `t` in JavaScript. Con `#eval` verifica anche che `printC` coincida con `print` e che Lean ricostruisca l'albero.

**Visits.lean.** `execTB` aggiunge a `execT` il contatore di visite di `decide` con i costi di `Budget.compile`. Teorema `budget_sound`: un esito con budget coincide con quello senza budget. `decide_sound` ne ricava la catena per una formula chiusa ben tipata: tabelle valide, budget e LIMIT, poi `Core.run`. Assiomi: propext, Quot.sound.

Catena attuale dal testo al valore:
1. `print_injective` lega il testo canonico all'albero.
2. `validate_ok` lega l'albero accettato a una formula `Formula.ok`.
3. Per le tabelle di spaces.json valgono `Tables.sound` (decide) e `decide_sound` (fino a `Core.run`).
4. `Transfer.transfer` porta `Core.run` alla semantica generale.

`visits_conformance.js` esegue `execTB` con `#eval` e `engine.decide` sugli stessi casi: 250 alberi (corpus e generatore tipato), 12 spazi, budget 7, 40, 400 e 4000. Le 12.000 esecuzioni coincidono nel valore e nelle visite residue; 7.412 terminano con LIMIT. Budget più alti fanno crescere la catena di chiusure dell'ambiente in `#eval` oltre la pila.

Ipotesi rimaste:
- le traduzioni manuali `check`, `execTB`, `term`/`items` e `lex` corrispondono al codice JavaScript; i test di conformità le confrontano senza dimostrarlo;
- la semantica ECMAScript di Number e `Int32`;
- l'espansione delle notazioni, controllata solo dal round trip;
- runtime, compilatore di Lean e motore JavaScript.

**Primo problema aperto:** ridurre le traduzioni manuali, per esempio estraendo `check` e `execTB` in JavaScript da Lean, oppure dimostrando l'equivalenza su un interprete JavaScript formalizzato. In alternativa, tornare alle congetture di preservazione con Mathlib (sezione 33).

## 36. Revisione indipendente delle variazioni e dei casi indecisi

**Le 24 formule di variations.py.** Ho classificato a mano i sei ordini dei quantificatori per le quattro matrici:
- `xyUV` dà T₀, T₁, T₂ e chiusure disgiunte (Urysohn);
- `xUyV` dà T_D con la sola distinzione, altrimenti discreto;
- `xUVy` dà T₁⁄₂ con la sola distinzione, altrimenti discreto;
- `UxyV` e `UxVy` danno T₁ con la sola distinzione, altrimenti al più un punto;
- `UVxy` dà sempre al più un punto.

La classificazione coincide con `interpretation()`. `tests/test_variations_independent.py` la confronta per calcolo con definizioni scritte da zero sui soli aperti, su tutti i 186 spazi fino a cinque punti. Lo stesso test controlla le implicazioni della catena sul campione e che nel finito T₁, T₂, chiusure disgiunte e discreto coincidano. È un controllo finito. Le equivalenze T_D e T₁⁄₂ sono dimostrate in Lean da Separation.lean (`oneEarly_iff_TD`, `bothEarly_iff_THalf`).

**I 40 casi indecisi del laboratorio.**
- I 16 dedotti richiedono solo due lemmi classici: compatto e T₂ implica regolare, compatto e regolare implica normale senza T₁. Entrambi si trovano in Engelking, General Topology, 3.1.9 e dintorni. Nel primo argomento di `COMPACT_RULES` va esplicitato che un chiuso di un compatto è compatto.
- I 24 confutati hanno tutti come conclusione il discreto e sono confutati da [0,1], che soddisfa tutte le altre proprietà di base. Ho controllato le proprietà di [0,1] nel catalogo.

`lean_ci` compila ora i due lemmi con Mathlib, insieme alle congetture.

## 37. Mathlib: tutte le congetture di preservazione supportate compilano

Run 49247140569 su aa0691f, 14 dicembre 2026, con Lean 4.19.0 e Mathlib v4.19.0. Entrambi i job sono riusciti e il banco di controllo è valido. Su Actions passano anche il job `studio` (`verify_all.py` completo) e i 29 test Node.

- Compilate con `infer_instance`: #32, #45, #46, #47, #49, #50.
- Compilate con prove manuali in `mda/verification/lean_ci.py` da rileggere:
  - #25, T₀ della somma, tramite inseparabilità e immersioni;
  - #29, T₁ della somma, perché l'immagine di un singoletto tramite un'immersione chiusa è chiusa;
  - #36, regolare della somma, con intorni chiusi immagine;
  - #39, normale del sottospazio chiuso;
  - #41, normale della somma, unendo le separazioni nelle due componenti;
  - #48, discreto del quoziente.
- Regole del laboratorio compilate: compatto e T₂ implica regolare, compatto e regolare implica normale.
- Escluse dal generatore: #51–55, classe indiscreta.

Ogni prova accettata usa solo propext, Classical.choice e Quot.sound. Il database non è cambiato. Le prove manuali escono dal sottoinsieme di `verify_proof`, quindi la promozione a proved richiede una decisione di Simone e un modo per registrare l'evidenza prodotta su Actions.

**Primo problema aperto:** decidere la promozione e definire come importare nel database il rapporto di Actions (commit, run, sorgente, assiomi). Poi estendere il generatore alla classe indiscreta.

## 38. P0.4 · decide estratto automaticamente da engine.js e dimostrato · 14 dicembre 2026 (Claude)

La traduzione manuale di `decide` è sostituita da un'estrazione meccanica. La catena dal codice JavaScript a `Core.run` è ora dimostrata in Lean, salvo le ipotesi elencate sotto.

**JsLib.lean.** Semantica del sottoinsieme di JavaScript usato da `decide`:
- valori: undefined, null, booleani, interi, stringhe, array, oggetti;
- `ToBoolean`, `===`, `typeof`, accesso a campi e indici, `ToInt32` e gli operatori `& | ^ ~ <<` in complemento a due;
- stato: la `Map` dell'ambiente e `budget.left`;
- eccezioni: LIMIT, `fail`, carburante, costrutto non supportato;
- istruzioni: `return`, `if`, `const`/`let`, destrutturazione, `for...of` con uscita anticipata, `switch` con ricaduta.

**extract.js.** Legge engine.js con acorn 8.19.2, trova `quant` e `decide` e genera DecideJs.lean usando solo JsLib. Il sottoinsieme è chiuso: un costrutto non previsto interrompe la traduzione con un errore. I corpi dei cicli diventano definizioni separate, con la ricorsione passata come parametro. Le definizioni generate sono `quant`, `ev_for1`, `ev` e `decide`. DecideJs.lean riporta lo SHA-256 di engine.js. `verify_all.py` lo rigenera e si ferma se il file nel repository è diverso.

**JsRun.lean.** Regole di esecuzione simbolica per ogni combinatore, valide per qualunque programma generato. Una regola dimostrata con `rfl` sarebbe usata da `simp` come riscrittura definizionale e costringerebbe il kernel a ricontrollare per riduzione l'intero programma. Per questo ogni regola ha una prova non definizionale, e `condR`, `optR` e `thenR` lasciano chiusi i rami non scelti.

**DecideLink.lean.** Codifica `encF`, `encT` e `encA` degli alberi come array, e `encS` dell'oggetto restituito da `model(m)`. Teoremi:
- `ev_term`: su un termine ben tipato, `ev` restituisce `valT` e consuma `Budget.nodes` visite, oppure LIMIT se il budget non basta;
- `ev_atom`: su un atomo restituisce `runT` con costo `Budget.atomCost`;
- `loop`: il ciclo generato coincide con `scanB`, elemento per elemento;
- `ev_formula`: su una formula `Formula.ok` l'esito coincide con `execTB`, valore, budget residuo e LIMIT, con l'ambiente JS coerente con quello di Lean;
- `decide_correct`: ogni valore restituito da `decide` estratto è `Formula.run` sullo spazio delle tabelle;
- `decide_limit`: l'unico errore possibile è LIMIT.

Ipotesi dei teoremi: `Tables.sound`, `shape` (n ≤ 30, lunghezze delle tabelle, famiglie solo con n ≤ 4), formula chiusa `Formula.ok`, carburante maggiore dell'altezza della formula. `tables_conformance.js` verifica `sound` e `shape` con `decide` per i 186 spazi di spaces.json. Assiomi: propext, Classical.choice, Quot.sound.

Comandi provati in locale, con Lean 4.19.0 ufficiale e acorn in `ACORN`: `node studio/lean/extract.js` e la compilazione di JsLib, JsRun, DecideJs e DecideLink (circa 25 secondi), poi `verify_all.py`. In CI il job `studio` installa acorn con npm.

Base fidata rimasta:
- acorn e la traduzione sintattica di extract.js;
- la corrispondenza fra le regole di JsLib e la specifica ECMAScript per i valori che il sottoinsieme produce;
- la codifica `encS` dell'oggetto di `model(m)` per i campi letti da `decide`;
- il compilatore e il kernel di Lean, il motore JavaScript.

`visits_conformance.js` continua a confrontare `engine.decide` con `execTB` su 12.000 esecuzioni. Con `ev_formula` lo stesso confronto vale anche per il codice estratto.

**Primo problema aperto:** applicare la stessa estrazione a `validate` e a `parse`, che usano `Map`, espressioni regolari e stringhe. Il passo successivo è estendere JsLib a quei costrutti.

## 39. P0.4 · validate estratto da engine.js · 14 dicembre 2026 (Claude)

`validate` è ora tradotto in Lean da extract.js (`MDA_EXTRACT=validate`, file ValidateJs.lean), come `decide` nella sezione 38. Il file nel repository deve coincidere con la rigenerazione; `verify_all.py` controlla entrambi i preset.

**JsLib esteso.** I nuovi costrutti valgono per qualunque funzione estratta:
- `Map` come valore (`Val.map`, chiavi testuali): `new Map()`, `new Map(m)`, `has`, `get`; `set` solo su una Map appena creata, così non ci sono alias;
- oggetti letterali costanti (`operators`, `ret`), `Object.hasOwn`;
- `ToPropertyKey` (`toKey`): un array usato come chiave diventa l'elenco dei suoi elementi separati da virgole;
- `+` fra numeri o fra stringhe, `>`, `?:`, `slice`, `map` con funzione freccia, `join` (`joinWith`);
- variabili `let` modificate solo con `++` da una funzione annidata: celle nell'ambiente con chiave `%nome`. Il traduttore rifiuta le funzioni che usano anche la Map dell'ambiente;
- espressioni regolari senza flag `u`, `i`, `m`, `y`: classi, sequenze, alternative, ripetizioni avide, ancore; `test` e `match` con flag `g`. Un testo con caratteri fuori dal piano di base dà `unsupported`;
- parametri con valore predefinito, applicato quando l'argomento è `undefined`;
- `===` fra un valore primitivo e un oggetto dà `false`; due oggetti restano `unsupported` (identità).

Correzioni rispetto alla versione della sezione 38: `gtE` valutava l'operando destro per primo; `strictEq` dava `unsupported` fra tipi diversi. DecideLink compila invariato.

**Conformità.** `validatejs_conformance.js` confronta l'esito di `engine.validate` con ValidateJs su 1563 alberi (360 accettati, 1203 rifiutati, 4 con generatori), inclusi i limiti di dimensione, profondità, quantificatori e nome legato, che Validate.lean non modella. Accordo esatto: stesso valore o rifiuto con `fail`. È un confronto `#eval`, non una prova.

**Comportamento trovato.** `engine.validate` accetta alberi con un operatore non testuale, ad esempio `[["not"], ["all","x","X",["eq","x","x"]]]`, perché `Object.hasOwn` e `operators[op]` convertono l'array nella stringa `not`. Validate.lean dichiarava che questi alberi sono sempre rifiutati: l'affermazione è falsa per `validate` preso da solo. `parse` non produce questi alberi, perché richiede una stringa in prima posizione. Gli altri percorsi che chiamano `validate` (grammatiche, mosse) vanno controllati.

**ValidateLink.lean.** `TV` descrive gli alberi di simboli, con una stringa in testa a ogni array; `toTree` li porta nel tipo `Tree` di Validate.lean; `CtxRel` lega la Map dei tipi allo scope. Teoremi:
- `visit_sound`: ogni chiamata di `visit` che termina restituisce il tipo calcolato da `Validate.check`, per foglie, operatori sconosciuti e i 20 operatori di `operators`;
- `validate_sound`: se `validate(t)` termina senza eccezione su un albero `TV`, `check` accetta `toTree t` come proposizione e il valore restituito è `t`. Con `Validate.validate_ok` si ottiene `Formula.ok`.

Entrambi valgono sotto l'ipotesi esplicita `QuantStep t`, il passo induttivo per `all` ed `ex`, non ancora dimostrato. Assiomi: propext, Classical.choice, Quot.sound; nessun `sorry`.

La prova usa una tattica di inversione (`inv1`): dall'esecuzione terminata con `ok` apre la prima azione ignota, divide sulle condizioni e scarta i rami che sollevano eccezioni. Gli operatori sono trattati con una sola inversione a `op` simbolico e una divisione finale sui 20 nomi; la firma concatenata dei tipi degli argomenti è invertita da `fin_op` (`tyStrs_parse`). Compilazione circa 75 secondi.

Comandi provati in locale con Lean 4.19.0 ufficiale: rigenerazione dei due preset di extract.js, compilazione di JsLib, JsRun, ValidateJs, DecideLink e ValidateLink, `validatejs_conformance.js`, `verify_all.py`.

**Aggiornamento, stessa giornata: `QuantStep` dimostrato.** ValidateQuant.lean contiene:
- `quant_step`: il passo induttivo per `all` ed `ex`, per ogni forma degli argomenti. Le forme diverse da `[x, k, b]` e i casi con `x` o `k` non testuali sono esclusi dall'inversione; nel caso principale l'ipotesi induttiva si applica alla chiamata ricorsiva con lo scope esteso (`ctx_bind`) e la Map senza `x` dà `sc x = none` (`fresh_none`);
- `validate_correct`: se `validate(t)` estratto da engine.js termina senza eccezione su un albero `TV`, `Validate.check` accetta `toTree t` come proposizione e il valore restituito è `t`. Nessuna ipotesi aperta;
- `validate_formula_ok`: con `Validate.validate_ok`, la traduzione dell'albero è una formula chiusa con `Formula.ok`.

Assiomi: propext, Classical.choice, Quot.sound. Nessun `sorry`. Per il caso principale la tattica `inv2` spinge la prosecuzione dentro i rami di `condR` e `optR` (`thenR_condR`, `thenR_optR`); usata solo qui, resta nei tempi. ValidateQuant compila in circa 7 minuti: il limite per modulo di `verify_all.py` passa a 30 minuti e quello del job `studio` a 90.

La catena è ora: `parse` (manuale, Parse.lean e Lex.lean) → `validate` estratto (`validate_correct`) → `Formula.ok` → `decide` estratto (`decide_correct`) → `Formula.run`. L'ipotesi `TV` vale per ogni albero prodotto da `parse`, ma il collegamento formale richiede `parse` estratto.

**Primo problema aperto:** estrarre `parse`. Le espressioni regolari e `match` con flag `g` sono già in JsLib. Mancano `notation` (Map con funzioni come valori, spread `...parts.slice(1)`) e la chiamata a `print`. Va poi dimostrato che l'albero restituito soddisfa `TV` e coincide con `Parse.lean`.

## 40. P0.3 · memoria, parole a 32 bit e tabelle finite

### 40.1 Dalla tabella condivisa alla semantica

In studio/lean/Store.lean l’interprete usa una Std.HashMap di nomi e naturali. Ogni ramo riceve la tabella restituita dal precedente. Non avviene alcun ripristino automatico delle variabili locali. L’invariante riguarda soltanto i nomi attivi nell’ambito esterno. Alla fine di un quantificatore possono rimanere valori locali nella tabella. Leggerli fuori dal loro ambito è escluso dal controllo di tipi e legami.

Store.simulation dimostra che per un contesto valido, una formula ben tipata e supportata e qualunque budget, il risultato coincide con quello del programma funzionale Budget e i legami attivi si conservano anche quando il calcolo si interrompe. Store.closed rende il risultato di una formula chiusa indipendente dal contenuto iniziale della tabella. Store.sound collega il valore booleano a General.satisfies e il residuo al costo. Store.exhausted caratterizza l’esaurimento delle visite. Si assumono al massimo cinque punti, ridotti a tre quando compare una quantificazione sulle famiglie.

**Perché serve il controllo degli ambiti.** Sullo spazio di due punti con aperti ∅, {0} e {0,1}, si consideri l’albero volutamente escluso dal linguaggio

```
(all x X (and (ex x X (eq x x)) (open (sing x))))
```

La variabile interna riusa un nome ancora attivo. L’interprete funzionale ritrova il punto esterno e fallisce per 1. La tabella senza ripristino trattiene 0 e restituisce vero. Il validatore respinge questo albero. Store.Regression conserva il caso, con un controllo eseguibile per il risultato della tabella. Se si vuole consentire il mascheramento di variabili occorre prima introdurre nomi freschi o ripristinare il legame precedente.

### 40.2 Rappresentazione numerica e costruzione delle tabelle

Word32.lean usa BitVec 32. Dimostra la correttezza degli operatori numerici usati per gli insiemi entro i limiti dichiarati, compreso il criterio di inclusione che usa un complemento bit a bit. evalSet_signed riguarda i termini. atom_correct collega gli otto predicati alla loro interpretazione matematica. Lo spostamento di 31 bit può produrre il segno negativo e la distanza 32 si riduce a zero. Questi sono controlli di confine, non un’autorizzazione ad aumentare la dimensione degli spazi.

NeighborhoodFold.lean confronta due definizioni di interno. Se la lista di aperti è valida e ciascun intorno indicato è aperto, contiene il punto ed è incluso in ogni aperto che lo contiene, il calcolo mediante intorni minimi coincide con il calcolo tramite unione degli aperti contenuti. init_inside e init_union collegano le riduzioni a 32 bit ai corrispondenti risultati su naturali. Store.run usa le tabelle specificate da Core. La loro costruzione è verificata separatamente sotto queste ipotesi.

### 40.3 Controlli riproducibili e limite della conclusione

Il comando python studio/lean/verify_all.py compila i moduli e prepara i file temporanei richiesti dai controlli differenziali.

- store_conformance.js osserva le letture e lo stato finale della Map del motore con dieci formule e cinque modelli, dal budget zero al costo più uno. I 1.167 casi includono 1.067 interruzioni intenzionali. Nessuna lettura di un nome assente è stata osservata.
- table_conformance.js confronta 186 modelli del catalogo, 5.063 interni e 2.358 unioni di famiglie. Controlla la validità dei modelli e la condizione sugli intorni minimi con valutazione eseguibile Lean. Non dimostra che il catalogo esaurisca le topologie a meno di omeomorfismo.
- budget_conformance.js confronta i risultati di JavaScript, Budget e Store alle tre soglie della sezione 31. I conteggi dei diversi controlli si sovrappongono.

**P0.3 resta aperta.** Il teorema riguarda un interprete Lean che riproduce le scelte operative del motore. Non è una derivazione dal sorgente ECMAScript. Il controllo eseguibile delle tabelle non autentica un archivio esterno. Obiettivo ulteriore per i certificati. Collegare l’identità del modello al dato di partenza con un certificato che controlli la lista degli intorni e la ricostruzione delle tabelle prima del trasferimento. Tenere separata la questione della corrispondenza con l’eseguibile. P0.4 resta dedicata alla traduzione dalla sorgente grezza.

## 41. P0.4 · contesto e corpo dei quantificatori (passaggio storico)

Integrazione di claude/lab-revisione fino a 7fdaad7 con e21ad85. La sezione 32 di e21ad85 è ora la 40. Il modulo indipendente che ricostruisce le tabelle è stato rinominato NeighborhoodFold per preservare Tables e i suoi utilizzatori. I due confronti sono inclusi in verify_all.py.

In QuantBody.lean, nello spazio dei nomi MDA.ValidateLink, tre lemmi preparano il passo induttivo della sezione 39.

- fresh_scope deduce dall’assenza di x nella Map che lo scope formale non assegna alcun dominio a x. Dopo l’inserimento, la relazione CtxRel vale ancora per ogni nome.
- quant_domain ricava dal successo di includes su una chiave stringa il dominio riconosciuto da dom e il tipo usato per il nuovo legame. X dà p, F dà f, O, C e S danno s.
- quant_body usa IH sul corpo con la Map estesa. Se la chiamata restituisce il tipo b, check assegna b al quantificatore completo, sia per all sia per ex.

Prima di ValidateQuant restava da dedurre dall’esecuzione di visit la forma a tre argomenti, la natura di stringa dei due nomi, il superamento dei controlli e il risultato della chiamata interna. Il lemma validate_correct ha poi chiuso questo obbligo. Restano distinti il vincolo TV, la correttezza dell’estrattore e il passaggio dal testo a un albero ammesso.

## 42. P0.4 · dal parser sui token al validatore e ripresa delle campagne

Codex ha verificato il confine sintattico indicato in PASSAGGIO_CODEX, sulla base di 7fdaad7 integrata in 0e92780.

In ParseTV.lean, value e values traducono le espressioni del parser in valori di JsLib. Il teorema parsed_shape dimostra per induzione simultanea sul carburante che ogni successo di term produce un valore TV e ogni successo di items una lista di valori TV. Il risultato ammette token arbitrari e un suffisso residuo. In particolare un operatore rappresentato da un array non può comparire nella posizione di testa di un nodo prodotto da term.

Per un consumo completo dei token, parsed_validate ricava il controllo di tipo e la restituzione dell’albero iniziale dal successo del validatore estratto senza generatori. Con l’integrazione di ValidateQuant la prova usa validate_correct senza ipotesi QuantStep. La precondizione TV è ora dedotta. La prova sul parser estratto in §43 segue una via indipendente dalla versione manuale sui token. La validità sintattica non implica che la formula sia vera.

Il parser JavaScript controlla il primo elemento delle liste. Le regole ammettono operatori fissi e le mosse interne sostituiscono argomenti o ricostruiscono nodi. La chiamata diretta a validate su valori arbitrari conserva il comportamento di conversione delle chiavi descritto nella sezione 39.

MDAResearch.run ora controlla la coda salvata prima di riprendere la ricerca. Verifica limiti, forma, rilettura e tipi con la grammatica corrente, radice, indici dei genitori, profondità, percorsi e corrispondenza dei pattern già visitati. Il controllo riguarda il percorso di ripresa di Studio. Non verifica la correttezza di ogni mossa né ricalcola firme, verdetti e contatori memorizzati. Per importare in futuro campagne esterne servirà una verifica separata della provenienza e delle evidenze.

Controlli mirati con Lean 4.19.0 su ParseTV.lean, compilazione del documento autonomo e 30 test JavaScript superati, inclusi otto casi di ripresa alterata. Il modulo è incluso in verify_all.py.

## 43. P0.4 · parse estratto da engine.js e catena completa sul testo · 14 dicembre 2026 (Claude)

`parse` e `print` di engine.js sono tradotti in Lean da extract.js con il preset `parse` (`MDA_EXTRACT=parse`), che genera ParseJs.lean. `verify_all.py` rigenera i tre preset e si ferma se un file differisce da quello registrato.

**Costrutti aggiunti a JsLib.lean**, con semantica scritta una volta e valida per ogni programma generato:
- `x++` postfisso su una cella (`postIncE`);
- array locale `const x=[]` usato solo con `push`, lettura e `return` (`scopedS`, `pushE`): la cella è inizializzata, usata e ripristinata;
- `while` con carburante (`whileS`): carburante esaurito dà `fuel`, mai un valore;
- `new Map([[k,v],…])` (`newMapArrE`);
- funzioni freccia come valori di una Map costante: extract.js le sostituisce con un'etichetta e genera `callFn`, che le esegue; la chiamata `f(...xs)` diventa `spreadE callFn`;
- funzioni ricorsive di primo livello (`term`) con carburante esplicito.

**Conformità.** `parsejs_conformance.js` confronta `engine.parse` con `ParseJs.parse 5000` via `#eval` su 3089 testi: corpus, notazioni, stampe di alberi casuali con mutazioni, limiti di profondità (31, 32, 33), di lunghezza (2400, 2401), espansioni della notazione oltre il limite. Accordo esatto su 1179 accettati e 1910 rifiutati. Unica differenza ammessa: un testo con caratteri fuori dal piano di base dà `unsupported`. È un confronto, non una prova.

**ParseLink.lean.** Teoremi:
- `term_ok`: ogni esecuzione di `term` che termina restituisce un albero `TV` e lascia invariata la cella `parts`. Induzione sul carburante; la tattica `pinv` inverte cicli, notazioni (`callFn`, sette casi), letture di token e blocchi con cella locale. Circa 25 secondi;
- `parse_tv`: se `parse(s)` estratto termina con un valore, il valore è un albero `TV`;
- `parse_validate`: se poi `validate` estratto termina, `Validate.check` accetta l'albero come proposizione e `Formula.ok` vale per la sua traduzione.

**Pipeline.lean.** `formula_enc`: per un albero `TV`, se `Validate.formula (toTree t) = some f` allora `encF f = t`. `text_decide`: per un testo `x`, se `parse` e `validate` estratti terminano, esiste una formula `f` con `Formula.ok` e `encF f = t`, e ogni valore restituito da `decide` estratto su `t` è `f.run` sullo spazio delle tabelle, sotto le ipotesi `T.sound` e `shape T` della sezione 38. Assiomi: propext, Classical.choice, Quot.sound; `formula_enc` solo propext e Quot.sound. Nessun `sorry`.

La catena dal testo al valore di verità è formale per le tre funzioni estratte. Ipotesi che restano fuori dalla prova: la semantica di JsLib è un modello di JavaScript, controllato solo dai confronti; extract.js e acorn non sono verificati; il carburante è un limite di Lean, non del motore (un esito `fuel` non è coperto dai teoremi, che parlano solo di esecuzioni terminate). `validate` è considerato senza generatori (`gens` vuota).

Comandi provati con Lean 4.19.0 ufficiale: rigenerazione dei tre preset, compilazione di JsLib, ParseJs, ValidateQuant (circa 7 minuti), ParseLink, DecideJs, DecideLink e Pipeline; `parsejs_conformance.js`; `verify_all.py` completo.

**Primo problema aperto:** il percorso reale di `compile` e `run` passa `validate(parse(src), gens)` con i generatori della grammatica e poi `concrete(tree, gens)`. Vanno estratti `grammar`, `concrete` e il confronto delle firme in `run` (esiti `refuted`, `bounded`, `unknown`), e collegati a `text_decide`. Le ipotesi `T.sound` e `shape T` per le tabelle costruite da `model(m)` sono verificate per istanza in Tables.lean, non per costruzione.

## 44. Implicazioni fra varianti in spazi topologici arbitrari

Una mossa genera una nuova formula. Un’implicazione richiede una giustificazione distinta. Studio usa le formule concrete nel percorso e ricostruisce i passaggi in entrambe le direzioni, senza assumere corretta la descrizione memorizzata della mossa. I profili finiti non intervengono nella derivazione.

In MoveProof.lean, Includes esprime il contenimento fra termini insiemistici sotto ogni assegnazione. Entails esprime l’implicazione fra formule nelle stesse condizioni. Entrambe quantificano su ogni spazio topologico, anche vuoto, senza vincoli di cardinalità. I lemmi trattano chiusura, interno, complemento, unione, intersezione, appartenenza, inclusione, disgiunzione, connettivi e quantificatori. La negazione e l’antecedente di un’implicazione invertono il verso. Il passaggio da universale a esistenziale richiede un dominio abitato. Il certificatore lo ammette per insiemi, aperti, chiusi e famiglie, lo esclude per il dominio dei punti. Lo scambio di quantificatori usa la commutazione delle assegnazioni di nomi distinti e il verso dal testimone uniforme a quello dipendente.

Studio confronta la partenza con ciascuna variante e prova a orientare gli archi registrati, inclusi quelli fra rami diversi. Due ricerche in ampiezza cercano percorsi di al più dieci implicazioni, da e verso la radice. Se manca un percorso completo, il pannello può proporre un tratto finale esplicitamente delimitato. Un’equivalenza richiede entrambe le prove. Il metodo può non trovare una dimostrazione esistente.

Il controllo locale path riceve esclusivamente una lista ordinata di formule. Ricostruisce il certificato, controlla il testo normalizzato e la buona formazione di ciascun nodo, compone link mediante chain e conclude MDAPath.result con General.satisfies. Il browser confronta l’impronta del sorgente prima di mostrare la verifica. Offline il file Lean è esportabile. La prova certifica gli enunciati concreti inclusi nel file. Non dimostra che la genealogia salvata sia autentica o che tutte le trasformazioni JavaScript future siano corrette.

## 45. Quando la ricerca finita non può trovare un controesempio

FiniteGap.lean distingue la validità su tutti gli spazi finiti dalla validità su uno spazio arbitrario. La finitezza si esprime con una lista che contiene ogni punto, ammettendo ripetizioni e lista vuota. Per induzione sulla lista, in uno spazio T₁ ogni insieme è aperto, poiché si possono escludere uno a uno i punti esterni. Ne seguono discretezza, apertura dei singoletti e separazione di Hausdorff. Su ℕ con la topologia cofinita valgono T₁ e le negazioni di tutte e tre le proprietà.

Gap combina le due conclusioni nello stesso teorema. I lemmi both ed either estendono la costruzione alle congiunzioni e disgiunzioni delle conclusioni riconosciute, perché il controesempio è comune. La scheda in Studio confronta T₁ con la variante concreta anche quando l’obiettivo della campagna è diverso. MDAGap.result controlla la formula esatta mediante il suo testo normalizzato. Si tratta di risultati classici e conseguenze formali. Nessuna novità bibliografica è attribuita automaticamente.

### Controlli e prossime priorità

- Eseguire node --test studio/test*.js, poi MDA_ALL_MOVES=1 node studio/lean/path_conformance.js con LEAN impostato al binario 4.19.0. La modalità estesa copre le prime mosse orientate del corpus. La suite ordinaria usa un sottoinsieme mirato, una polarità deliberatamente errata e una conclusione composta per Gap.
- Per l’interfaccia eseguire studio/check_browser.py e studio/check_local_lean.py con CHROMIUM configurato. La seconda prova controlla entrambe le nuove risposte del servizio dal browser.
- Claude segue la semantica dei generatori e il confronto delle firme. Codex proseguirà sulle trasformazioni che richiedono ipotesi esplicite e sulla composizione con altri modelli infiniti. Separare sempre ipotesi del teorema, evidenza sperimentale, esito di Lean e stato bibliografico.

## 46. Esperimento riproducibile · il limite dei modelli finiti

Aprire Studio, entrare nel Laboratorio, aprire Cronologia e importare studio/examples/finito-infinito.json. Avviare la ricerca e scegliere Tutti. La partenza è la discretezza. L’obiettivo è T₁. In questo esempio la domanda sul limite della ricerca finita si legge nel verso **obiettivo ⇒ variante**.

Con le impostazioni salvate, il motore esamina 14 spazi del catalogo e genera 33 formule, radice compresa. Le quattro righe seguenti hanno un certificato Gap. I numeri identificano questa esecuzione e possono cambiare se si modifica l’ordine di ricerca.

| Nodo | Proprietà | Esempio del fallimento su ℕ cofinita |
|---|---|---|
| 0 | Ogni sottoinsieme è aperto | {0} non è aperto |
| 2 | Ogni chiuso è aperto | {0} è chiuso ma non aperto |
| 3 | Ogni sottoinsieme è chiuso | ℕ ∖ {0} non è chiuso |
| 8 | Ogni aperto è chiuso | ℕ ∖ {0} è aperto ma non chiuso |

Il confronto finito conserva lo stato bounded. I teoremi closedGap, allClosedGap e openGap, insieme a discGap, spiegano perché l’implicazione è vera su tutti gli spazi finiti e falsa sullo stesso spazio infinito. Le quattro formule non rappresentano quattro scoperte indipendenti. Per esempio, per passaggio ai complementari, ogni aperto è chiuso se e solo se ogni chiuso è aperto. In FiniteGap.lean, disc_iff_closed e swap_complements dimostrano le due equivalenze per ogni spazio. Il teorema two_classes usa lo spazio indiscreto su Bool per separare i due gruppi. Qui i nodi 2 e 8 sono veri, 0 e 3 falsi. Questo testimone separa le proprietà fra loro e non è T₁. Le quattro formule rappresentano esattamente due classi di equivalenza semantica. Il riconoscimento attuale riguarda queste forme specifiche e non costituisce un decisore di equivalenza generale.

Il test offline ha importato il JSON, eseguito la campagna, contato le quattro segnalazioni e scaricato dal nodo 8 il file compilato da Lean. La suite estesa dei percorsi ha controllato 576 prime mosse orientate del corpus più 35 casi mirati, respingendo il controllo con polarità invertita.

## 47. Riconoscimento delle rinomine e verifica sul testo originale

Nel Laboratorio, inserire (all Z S (open Z)) e aprire la verifica. La proprietà coincide con la discretezza del corpus, che usa A al posto di Z. Studio mostra la formula di riferimento, consente di esportare l’equivalenza e applica anche il controllo di §45 al testo con Z. Il servizio locale rigenera la prova dalle formule ricevute.

La chiave usata da MDAResearch.canonical è ora condivisa con il generatore dei certificati. Per ogni occorrenza si registra la posizione del quantificatore che la lega. Si conservano tipo di quantificatore, dominio, operatori e ordine degli argomenti. La chiave viene calcolata su alberi concreti validati. Una variabile libera produce un errore. La riduzione più ampia usata durante la ricerca resta separata.

Per due formule con la stessa chiave, MDAPath.result enuncia un bicondizionale in ogni spazio. Lean verifica la buona formazione, il testo di entrambe le formule e l’uguaglianza definizionale delle interpretazioni dopo lo sviluppo della semantica. Il generatore per MDAGap.result mantiene la formula originale come conclusione e riusa il teorema di riferimento attraverso la stessa riduzione. Il confronto JavaScript seleziona i candidati. La verifica del certificato riguarda la coppia particolare e non costituisce una prova della correttezza universale della funzione JavaScript.

Il controllo ordinario in studio/lean/path_conformance.js aggiunge alle 35 prove mirate una rinomina di ciascuna delle 49 formule del corpus. Un controllo negativo modifica insieme il testo e l’albero per spostare un’occorrenza dal quantificatore esterno a quello interno. I limiti di ricorsione per l’elaborazione sono impostati localmente nei file generati. Per formule non riconducibili a una rinomina, resta da cercare una prova distinta, per esempio attraverso la composizione di implicazioni.

## 48. P0.4 · generatori, `concrete` e confronto delle firme · 15 dicembre 2026 (Claude)

Risponde alla consegna di Codex del 15 dicembre (docs/STUDIO_CLAUDE.md sul ramo `codex/lean-statement-binding`). engine.js non è modificato: una ricostruzione cambierebbe MDA-Studio.html, in lavorazione presso Codex.

Estrazione. extract.js ha due nuovi preset. `concrete` genera ConcreteJs.lean (`concrete` e `quant`). `compare` genera CompareJs.lean: la funzione `check` annidata in `run` è estratta sul posto (opzione `within`), con `witness` e `pool` come parametri astratti. JsLib aggiunge array letterali con spread (`catE`), `slice(i,j)` (`slice2E`), assegnamento a una cella (`assignE`), indicizzazione di stringhe e array (`atE`) e il ciclo `for(let i=e; c; i++)` con indice non assegnato nel corpo. `verify_all.py` rigenera i cinque preset e si ferma su ogni differenza.

Generatori (GenLink.lean, GenQuant.lean). `concreteV gl` è la specifica di `concrete`: un nodo il cui operatore è un generatore viene sostituito dal suo primo argomento concretizzato (produzione identica); i quantificatori conservano variabile e dominio; gli altri nodi sono visitati argomento per argomento. Le espansioni delle regole producono alberi nuovi che `run` rivalida con `gens` (`expand`), quindi rientrano nello stesso teorema. Teoremi:
- `concrete_run`: ogni esecuzione terminata di `concrete` estratto su un albero `TV` restituisce `concreteV gl t`;
- `validate_gen`: se `validate(t, gens)` estratto termina e `GensOk gl`, allora `Validate.check` accetta `concreteV gl t` come proposizione chiusa e il valore restituito è `t`. Copre foglie, operatori, generatori annidati e quantificatori (`quant_step_gen`), per ogni mappa `gl` e qualunque sorta vi sia registrata;
- `check_tv`: un albero accettato da `Validate.check` è `TV`;
- `concreteV_nil`: con mappa vuota `concreteV` è l'identità sugli alberi accettati (regressione).

Ipotesi `GensOk gl`: nessun generatore si chiama `all` o `ex`. È necessaria: `validate` controlla i quantificatori prima dei generatori, `concrete` fa il contrario. Controesempio minimo in gens_conformance.js: con un generatore `all`, `validate` accetta `["all","x","X",["eq","x","x"]]`, `concrete` restituisce `"x"` e `validate("x")` fallisce. `grammar` rifiuta questi nomi, ma la proprietà è controllata su campioni, non dimostrata su `grammar`, che non è estratta.

Pipeline (PipelineGen.lean). `text_decide_gen`: dal testo, se `parse`, `validate` con `gens` e `concrete` estratti terminano, il risultato è `concreteV gl t`, codifica una formula chiusa ben formata e ogni valore di `decide` estratto è `Formula.run` sullo spazio (ipotesi sulle tabelle della sezione 38). `concrete_empty`: dopo `validate` senza mappa, `concrete` con mappa vuota restituisce l'albero; `text_decide` resta valido come caso senza generatori.

Confronto delle firme (CompareLink.lean). `check_spec`: se `check(a,b)` estratto termina su stringhe del piano di base, l'esito è esattamente uno dei tre:
- `refuted` con il primo indice `j` in cui `a[j]='1'` e `b[j]='0'`, nessun indice precedente di quel tipo, e testimone `witness(pool[j])`;
- `unknown` se non c'è tale indice ma c'è un indice con `?` che non è già deciso (`a[i]≠'0'`, `b[i]≠'1'`);
- `bounded` altrimenti.
`refuted_sound`: l'indice restituito indica un modello comune in cui la premessa vale e la conclusione no. `bounded_sound`: se le firme sono fatte di bit completi, sono allineate (`a.length ≤ b.length`) e calcolate sugli stessi modelli (`SigOk`), l'implicazione vale su ogni modello esaminato. `refuted_wins`: un `?` non cancella un controesempio. `misaligned`: `check("1","")` dà `bounded`, quindi l'allineamento è un'ipotesi necessaria. In `run` la direzione diretta è `check(bits, target)`, l'inversa `check(target, bits)`; i teoremi valgono per entrambe scambiando gli argomenti.

Ordine e identità dei modelli: in `run` la firma scorre `pool = models.filter(s => s.m.length <= cfg.modelSize)` nell'ordine di spaces.json, con `modelSize = min(size,3)` in modalità famiglie (quantificatori su F nella radice o nell'obiettivo; le mosse non introducono F). Il budget di 3.000.000 visite è condiviso: al LIMIT il resto della firma è riempito di `?` fino alla lunghezza di `pool`. La funzione `signature` non è estratta: `SigOk` e l'allineamento sono ipotesi.

Terminazione (ConcreteTerm.lean). `concrete_total`: per ogni albero `TV` esiste un carburante oltre il quale `concrete` estratto termina con `concreteV gl t` senza cambiare lo stato. Riguarda la sola sostituzione per identità. La generazione ricorsiva di nuove varianti con le regole termina per `depth`, `max` e budget di `run`, ed è separata: non è oggetto di questo teorema.

Nomi di generatori e variabili legate. I generatori si riconoscono solo in testa a un nodo, le variabili solo come foglie: `validate_gen` non richiede ipotesi sui nomi oltre a `GensOk`. Regressione in gens_conformance.js: con `gen P B`, `(all P X (P (eq P P)))` diventa `(all P X (eq P P))`, mentre `(all P S (P P))` è rifiutata.

Righe di `run`. Ogni riga registra `formula = print(concrete(item.tree, gens))`, e `routes`/`pathProof` di certificate.js la rileggono con `validate(parse(formula))` senza generatori. `text_decide_gen` garantisce che l'albero concreto codifica una formula chiusa; il passaggio dal testo stampato all'albero (`parse(print(c)) = c`) è dimostrato solo sul modello manuale (Lex.parse_print), non sulle funzioni estratte. gens_conformance.js lo controlla su 48 righe reali di `run` con le quattro grammatiche.

Conformità (`#eval`, non prove). gens_conformance.js: 4 grammatiche accettate, 11 rifiutate (nomi riservati, tipi incompatibili, sorte sconosciute, duplicati, usi eccessivi), 1446 alberi in cui `concrete` estratto coincide con engine.js; dei 514 accettati (45 con generatori) ognuno è accettato di nuovo dopo `concrete`. compare_conformance.js: 1214 coppie di firme (complete, con `?`, invertite, disallineate, vuote e righe di campagne reali in entrambe le direzioni), accordo esatto con la `check` di engine.js (368 refuted, 371 unknown, 475 bounded).

Assiomi: `check_spec`, `refuted_wins`, `misaligned` propext e Quot.sound; `bounded_sound` solo propext; `concrete_run`, `concreteV_nil` propext e Quot.sound; `validate_gen`, `quant_step_gen`, `text_decide_gen`, `concrete_empty` propext, Classical.choice, Quot.sound. Nessun `sorry`, nessun assioma nuovo. GenQuant compila in circa 6 minuti e mezzo, GenLink in 2.

**Primo problema aperto:** estrarre `signature` (con try/catch su LIMIT e `padEnd`) per dimostrare `SigOk` e l'allineamento invece di assumerli; poi dimostrare `parse(print(c)) = c` sulle funzioni estratte, che chiude il passaggio dalla riga a `routes`, e infine estrarre `grammar` per ricavare `GensOk`.

## 49. Dal testo alla conseguenza topologica

Una firma registra, per ciascuno spazio di una lista ordinata, vero, falso oppure una valutazione interrotta. Una stringa più corta, anche senza punti interrogativi, non costituisce una firma valida per quella lista. Lo stesso vale se cambia l’ordine dei modelli. Il confronto isolato non controlla queste precondizioni.

- In `Signature.lean`, `Certified` lega lunghezza, alfabeto e significato dei valori decisi alla stessa lista. Nel modello di costo di `Budget`, `complete` caratterizza la soglia esatta di completamento. `stableRef` e `stableBounded` trattano gli aumenti di budget. La soglia esatta non è ancora dimostrata per il ciclo JavaScript.
- In `ExtractedScan.lean`, `run` è un ciclo scritto in Lean che chiama `DecideJs.decide` estratto. Riutilizza il budget residuo. Soltanto LIMIT produce una coda di risposte indeterminate. `certifiedRun` costruisce la certificazione, `compareRuns` la compone con `CompareJs.check`. In `VisitStability.lean`, `exec_more` conserva valore, ambiente e incremento del residuo. `stableRun` conserva ciascun carattere deciso quando si aumentano le visite a profondità di ricorsione sufficiente.
- In `Campaign.lean`, `textVerdict` parte da due testi per cui parse, validate e concrete estratti hanno avuto successo con la stessa mappa di generatori ammessa. Ogni albero concreto determina un’unica formula chiusa. Su tabelle ordinate comuni, corrette e valide, con ricorsione sufficiente e budget di visite indipendenti, il risultato del confronto estratto, se termina con successo, soddisfa `Outcome`.

Un esito `refuted` garantisce che nella lista esiste uno spazio che soddisfa la premessa e smentisce la conclusione. Questo basta a confutare l’implicazione universale. Un esito `bounded` garantisce l’implicazione in ogni spazio della lista, anche se qualche valutazione irrilevante rimane ignota. Una lista vuota soddisfa questa condizione vacuamente. Un esito `unknown` individua almeno una posizione ancora decisiva. L’indice matematico e il contenuto del testimone visualizzato richiedono un ulteriore collegamento.

## 50. Corpus generato al bisogno

Decisione di Simone. Tenere separati il vocabolario di partenza, le osservazioni delle campagne e i risultati dimostrati. Il corpus dei lemmi cresce quando un problema richiede un passaggio riutilizzabile. Non si aggiunge una regola per ogni singola variante.

In Verifica, «Raccogli le implicazioni della campagna» costruisce su richiesta un file Lean unico. Considera i percorsi riconosciuti tra radice e varianti in entrambi i versi, fino a dieci passi per percorso. Deduplica formule per testo canonico e passi per coppia orientata. Ricontrolla la regola sul contenuto di ogni passo. Compone i lemmi per transitività e genera un’equivalenza quando ci sono entrambi i versi. Il confronto dei profili finiti non autorizza alcun passaggio. Il file generato resta da verificare. I percorsi senza derivazione riconosciuta rimangono aperti.

Il passo seguente è conservare le dipendenze fra enunciati attraverso campagne diverse, insieme a ipotesi, sorgenti, versione della semantica, prova e controllo Lean. Una modifica alle ipotesi o alla semantica richiede una nuova verifica dei risultati dipendenti. Per evitare duplicati servono prove di equivalenza o rinomine verificate. La coincidenza empirica non basta.

## 51. Verifica del campione, infinità e ripresa

Per un esito limitato al campione, `Sample.correct` verifica gli aperti e ricalcola l’implicazione su ciascun modello esplicito, poi la trasferisce alla semantica generale. Il certificato include entrambe le formule concrete e la lista. È scaricabile e verificabile nel servizio locale. Una scadenza del tempo non costituisce una confutazione. Una prova su questa lista non dimostra l’esaustività del catalogo.

Per le conclusioni riconosciute da `FiniteGap`, `infiniteOfFailure` dimostra che nessuna lista finita può coprire lo spazio di un controesempio T₁. Un’applicazione è `hyperconnectedInfinite`. Se uno spazio T₁ contiene due punti distinti e due aperti non vuoti si intersecano sempre, allora è infinito. Infatti, nel caso finito i due singoletti sarebbero aperti e disgiunti. Senza l’ipotesi sui due punti basta un singoletto a smentire la conclusione. Esempio riproducibile in `studio/examples/iperconnesso.json`.

La ripresa controlla ordine dei modelli, firma obiettivo ricalcolata, struttura delle firme, formule concrete, gruppi, conteggi, verdetti e testimoni. Per salvataggi precedenti privi dell’ordine ripete il prefisso. Il controllo strutturale sui salvataggi nuovi non autentica i dati e non ricalcola ogni bit della cronologia.

## 52. Audit e criteri per le prossime consegne

1. **Corrispondenza operativa.** Estrarre il ciclo reale di firma con eccezioni e riempimento, provarne la coincidenza con `ExtractedScan.run`, collegare la selezione delle tabelle e la rappresentazione del testimone all’indice. Dimostrare che la grammatica letta garantisce `GensOk`. Esplicitare quali componenti dell’estrattore, del modello ECMAScript e del runtime restano fidati. Separare terminazione, correttezza condizionale e costo esatto.
2. **Ricerca autonoma.** Da una coppia aperta generare sottoproblemi, privilegiare il lemma più riutilizzabile e cercare anche modelli simbolici infiniti. Misurare quante domande vengono risolte a parità di budget. Dimostrare la conservazione dei risultati sotto riduzione della ricerca e ripresa. Estendere il linguaggio solo insieme a semantica, controllo dei tipi e prove di trasferimento.
3. **Letteratura.** Registrare per ogni confronto fonte, ipotesi, direzione e differenze rispetto all’enunciato. Un risultato senza corrispondenze resta da valutare. La verifica Lean e la valutazione di originalità hanno scopi distinti.

Controlli differenziali della consegna. 2.359 esecuzioni sulle firme, incluse 1.771 parziali, 196 soglie e 223 confronti anche con il ciclo che usa il valutatore estratto. I test includono catalogo vuoto, ordine inverso e duplicati. Sono controlli sperimentali complementari alle dimostrazioni.

## 53. Sottoproblemi condivisi su richiesta

Esperimento Node separato dall'interfaccia. Eseguire `node --test experiments/test_lemma_queue.js` oppure passare a `node experiments/lemma_queue.js` su stdin un JSON con questions (lista di oggetti left e right in MDA/1 concreto), budget intero in nodi, size da 0 a 5 (default 3), policy fifo o reuse. Dipendenze engine, checker, research e spaces del commit 9595ed9.

Per ogni spazio, (∨ Pᵢ) → (∧ Qⱼ) vale esattamente quando valgono tutte le Pᵢ → Qⱼ. Infatti ciascuna Pᵢ implica la disgiunzione, e viceversa un disgiunto vero basta per ottenere ogni Qⱼ dalle implicazioni. Si scindono solo i connettivi esterni. Le coppie orientate coincidono a meno di rinomina legata. Una tavola di verità chiude un nodo, un testimone viene ricontrollato con MDACheck anche su ogni domanda originale. Una scansione negativa resta aperta, inclusi i casi saltati. Nessun certificato Lean nuovo.

Sei test superati. Una confutazione su due punti risolve tre domande costruite per condividere un nodo contro zero in ordine FIFO. Sul campione sistematico di 100 domande (cinque premesse per venti coppie ordinate di conclusioni diverse, inclusi gli ordini simmetrici), FIFO e reuse risolvono rispettivamente 20 e 16 a cinque nodi, 38 e 32 a dieci, 84 entrambe a 25. A budget pieno concordano anche con le esecuzioni isolate. FIFO resta predefinita. Il budget non misura il tempo. Discreto e T₁ restano aperti in entrambe le direzioni sul catalogo di 186 spazi. Da studiare selezione per costo e probabilità di chiusura, formalizzazione e modelli infiniti.

## 54. Decisione simbolica sui singoletti e sintesi di ipotesi

Domanda. Quali implicazioni sfuggono a tutti gli spazi finiti? Modulo sperimentale Node experiments/point_types.js. Dipendenze engine, spaces, checker e research del ramo a 72b0b3e. Nessuna modifica al linguaggio, all'HTML o al verificatore Lean. In lemma_queue passare exact=true per attivarlo prima della ricerca finita. Il limite size riguarda solo la ricerca ordinaria, non i rappresentanti della procedura esatta. Fuori frammento decide restituisce null e la coda usa il metodo precedente. Una confutazione infinita su un figlio con genitore fuori frammento lascia il genitore in review.

### Teorema di riduzione

Sono ammesse formule chiuse con quantificatori su X, connettivi booleani, x=x, O(x) e C(x), dove O e C significano singoletto aperto e chiuso. Non è ammessa l'uguaglianza tra variabili distinte. Per un punto poniamo t=O+2C con valori booleani convertiti in 0 e 1. Il supporto è l'insieme dei tipi realizzati, codificato dalla somma dei 2^t senza ripetizioni.

Due assegnazioni che concordano nei tipi delle variabili libere danno lo stesso valore in spazi con lo stesso supporto. Per induzione, gli atomi dipendono solo dal tipo, i connettivi conservano l'invariante e, per ogni istanza di un quantificatore, si può scegliere nell'altro spazio un punto dello stesso tipo. Vale anche per il vuoto, con universale vero ed esistenziale falso.

Dei 16 supporti, 2 e 10 sono impossibili. Vi sarebbero solo punti aperti e almeno un punto non chiuso, mentre ogni complemento sarebbe unione di singoletti aperti. Il catalogo fornisce testimoni finiti per 0,1,3,5,6,7,8,9,11,13,14,15. Il modulo ne controlla gli aperti con MDACheck. I supporti 4 e 12 hanno tutti i punti chiusi e almeno uno non aperto. Su uno spazio finito ogni complemento sarebbe unione finita di chiusi, assurdo. Su N con topologia cofinita ogni singoletto è chiuso e nessuno è aperto (4). Aggiungendo in somma topologica un punto isolato si aggiunge esattamente il tipo 3 (12). Questo esaurisce le possibilità. Una implicazione è valida se e solo se i supporti della premessa sono inclusi in quelli della conclusione. Argomento matematico e implementazione JS, senza certificazione Lean. Per l'infinito replay rivaluta la stessa semantica simbolica, non costituisce una seconda verifica indipendente.

### Esperimento e riproduzione

Eseguire `node --test experiments/test_lemma_queue.js experiments/test_point_types.js`. Tredici test superati, inclusi 8.928 confronti di 48 formule sui 186 spazi e controllo dei testimoni finiti. Sulla griglia ordinata di 16 predicati universali per 16 (incluse identità e varianti semanticamente equivalenti), budget 256 e size 5, il metodo §53 risolve 167 casi. Il metodo esatto concorda su tutti e decide i 256 casi con 93 implicazioni valide, 151 confutazioni finite e 12 necessariamente infinite. Non è una misura delle prestazioni sull'intero corpus.

Esempio da inviare su stdin a `node experiments/point_types.js` per valutare entrambe le direzioni e le riparazioni.

    {"left":"(all x X (closed (sing x)))","right":"(all x X (open (sing x)))"}

La direzione T₁ verso discreto fallisce sui supporti 4 e 12, la reciproca vale sempre. Si enumerano fino a 14 condizioni universali locali non costanti compatibili con i limiti sintattici. Si escludono quelle che bastano da sole o ammettono con la premessa solo il vuoto o nessun modello. Si ricontrolla la congiunzione e si segnalano le alternative strettamente più deboli fra quelle generate. In questo esempio C→O è più debole di C↔O (il supporto 3 le distingue). Sotto T₁ entrambe riformulano la conclusione. Il filtro non garantisce interesse o originalità.

### Prossime tappe

1. Certificare in Lean la riduzione per induzione, i rappresentanti e il collegamento al testo concreto. Confrontare le 256 decisioni con certificati controllati.
2. Ammettere x=y tra variabili diverse. Servono molteplicità dei tipi e vincoli di realizzabilità. Prima prova discriminante, distinguere un singoletto da due punti discreti, entrambi con supporto 8.
3. Cercare ponti in un vocabolario separato dalla conclusione, penalizzare le riformulazioni e misurare il riuso su domande escluse dalla selezione. Solo dopo integrare i risultati in Studio distinguendo provenienza e tipo di verifica.

## 55. Rete di implicazioni e selezione delle domande

La [checklist](docs/CHECKLIST_MDA.md) ordina il progetto per capacità trasferibili. Claude segue il collegamento al valutatore e le prove astratte della rete. Codex segue il prototipo Node, separato da Studio. Base 7511cc1, catalogo spaces.json, engine, checker e moduli §§53–54. Nessuna dipendenza esterna.

Comandi dalla radice.

    node --test experiments/test_*.js
    node experiments/network.js < experiments/network_example.json

L'input contiene formulas (testi concreti), queries (coppie orientate di indici da zero), budget in sottoproblemi e rounds per aggiungere domande. Il motore esatto è attivo salvo exact=false. Il parametro size limita la scansione ordinaria. Il risultato conserva la campagna e le sue fonti. Per ogni arco dedotto matrix.path contiene indici di queries in ordine. Il cammino vuoto prova la riflessività. Due cammini reciproci determinano una classe. covers descrive la riduzione transitiva dell'ordine conosciuto, che può cambiare con nuove prove. Una direzione provata e una aperta non attestano una specializzazione stretta.

Ogni modello finito viene rivalutato con MDACheck su tutte le formule. Un risultato non valutabile resta null. Per un modello infinito si usa soltanto il frammento di §54. Ogni coppia vera/falsa confuta l'implicazione corrispondente. Una contraddizione fra cammino e modello interrompe la costruzione. Per invalidare una dipendenza si elimina la domanda e si ricostruisce da capo. Non si caricano verdetti esterni. Sono risultati JS con provenienza, non certificati Lean.

L'agenda ordina le coppie aperte per numero di direzioni che una prova chiuderebbe, poi privilegia la reciproca già decisa. Il guadagno è condizionale e non stima il costo. Si prova un rappresentante per classe e si evitano ripetizioni, anche quando una formulazione alternativa potrebbe aiutare. Ogni passo riesegue la coda FIFO. Il budget limita il numero di nodi della campagna finale, non il tempo cumulativo. pending registra le domande senza esito diretto, matrix la conoscenza complessiva.

Venti test superati. Esempio con sei formule su non vuotezza, chiusura degli aperti, cardinalità al più uno e congiunzioni. Da otto domande orientate emergono 10 prove e 18 confutazioni con tre modelli, su 30 direzioni non riflessive. Tutti i 28 esiti concordano con esecuzioni singole dello stesso motore. Due passi automatici provano 0→5 e lasciano aperta 5→4. Quest'ultima è valida perché con al più un punto gli unici sottoinsiemi sono vuoto e spazio intero. Il prototipo non la dimostra. Il test misura la copertura su questo esempio, non una riduzione del tempo.

Prossimo obiettivo. Ricavare dalle domande irrisolte lemmi sul dominio e sulle parti, con riuso su problemi esclusi dalla scelta. Confrontare costi comprensivi delle rivalutazioni. Separare propagazione logica, ricerca di nuovi archi e integrazione persistente.

## 55 bis. Firma e testimone estratti da `run` · 15 dicembre 2026, notte (Claude)

Risponde alla consegna «Dalla firma JavaScript al controesempio certificato». engine.js non è modificato.

Estrazione. Il preset `signature` estrae la funzione annidata in `run` (SignatureJs.lean). JsLib aggiunge:
- `callOut`: chiamata a una funzione separata, con variabili locali proprie e contatore `left` condiviso;
- `setLeft` per `budget={left:N}` e `leftE` per leggerne il campo;
- `forOfL` con `break` e `return` (tipo `Ctl`);
- `tryLimitS` per `try {…} catch (e) { if (e !== LIMIT) throw e; … }`: intercetta solo LIMIT, e il gestore riparte dallo stato all'ingresso del blocco;
- `padEndE`.
Il contatore statistico `used` è escluso dal preset e dichiarato nell'intestazione del file generato. Il preset `witness` estrae `witness` (WitnessJs.lean); JsLib aggiunge `filter` con funzione freccia.

Firma (SignatureLink.lean).
- `signature_run`: se `ExtractedScan.run c f ts 3000000 = .ok cs`, la firma estratta, con `decide` estratto e `pool = ts.map encS`, restituisce esattamente `String.mk cs`, compresa la coda di `?` scritta da `padEnd`.
- `signature_run_err`: ogni errore di `ExtractedScan.run` diverso da `unsupported` è anche l'errore della firma. In particolare `fuel` (ricorsore esaurito) resta un errore e non diventa `?`.
- `signature_certified`: per una formula chiusa ben formata, carburante sufficiente e tabelle corrette, la firma estratta termina ed è `Certified` sulla lista dei modelli nello stesso ordine; la lunghezza è sempre quella della lista, quindi una firma troncata non è mai certificata.
- La prova passa per `scanD`, il ciclo Lean su un `decide` qualsiasi (`signature_ok`, `signature_err`), e `scanD_extracted` lo identifica con `ExtractedScan.run`.
- Il caso `unsupported` è escluso perché il motore prosegue dove il ciclo Lean si ferma (valore non booleano o `left` negativo). Per formule ben formate non accade (`ExtractedScan.one`).

Testimone (WitnessLink.lean).
- `witness_spec`: su un oggetto modello che mostra `m` con `n` elementi, `X = [0,…,n-1]` e `O` con maschere sotto 32 (`Shows`, n ≤ 5), `witness` estratto restituisce `{n, opens}` con gli aperti come liste di punti.
- `decode_witness`: da `n` e dagli aperti mostrati si ricostruisce lo stesso `Core.Space` (maschere sotto `2^n`).
- `compare_witness`: se il confronto estratto, con `witness` estratto e il catalogo nell'ordine delle firme, restituisce `refuted`, il testimone decodifica nel modello di indice `i`, primo indice con premessa 1 e conclusione 0. In quel modello la premessa vale e la conclusione no.
- Il test `(1<<i)&k` è controllato con `decide` su tutti i punti e le maschere fino a cinque punti.

Assiomi: `signature_run`, `signature_run_err`, `scanD_extracted`, `witness_spec`, `decode_witness` propext e Quot.sound; `signature_certified` e `compare_witness` anche Classical.choice. Nessun `sorry`.

Conformità (`#eval`, non prove).
- signaturejs_conformance.js: 746 firme concordi con `run` di engine.js, di cui 471 parziali, con:
  - 11 budget iniziali estratti dal sorgente modificato;
  - 218 budget ai confini fra modelli: esaurimento al primo modello, completamento esatto, modello successivo;
  - cataloghi vuoto, ordinato, inverso e con duplicati.
  Inoltre 36 errori `fuel` di `decide` restano errori.
- witness_conformance.js: 9 esiti `refuted` reali in tre cataloghi (ordinato, inverso, con duplicati) hanno il testimone del primo indice e si decodificano nel modello; con catalogo vuoto nessun esito `refuted`.

Ipotesi residue:
- semantica di JsLib, extract.js e acorn non verificati;
- `tryLimitS` riparte dallo stato all'ingresso del `try`: corretto per `signature`, dove il gestore legge `bits` e `pool`, ma non per un gestore che leggesse `budget.left`;
- `decide` riceve `encS t`, senza il campo `m`, mentre `witness` legge l'oggetto con `m`. Che i due siano lo stesso oggetto JavaScript è un'ipotesi. Lemma mancante proposto: `DecideJs.decide f c (encSM t v) st = DecideJs.decide f c (encS t) st`, dove `encSM` aggiunge `("m", v)` in coda.

**Primo problema aperto:** estrarre `grammar` e dimostrare `grammar_gensOk : grammar fuel (.str text) st = .ok (.map gl, st') → GensOk gl`. Servono in JsLib `match` con gruppi, `split`, `trim`, `startsWith`, `Object.hasOwn` e `flat(Infinity)`. Poi il lemma `encSM` per unire firma e testimone sullo stesso oggetto.

## 56. Vincoli di cardinalità ricavati dalle domande · 18 dicembre 2026

Base 8e5b63c con integrazione e3db207 di Claude (§55 bis, già §53 nel suo ramo). Gli esperimenti Node restano separati da Studio. In experiments/lemma_queue.js, con exact attivo, dopo i tipi puntuali e le tautologie, cardinality.js cerca le cardinalità compatibili con premessa vera e conclusione falsa. Il catalogo di riferimento per i confronti è studio/spaces.json di questa revisione.

Argomento di correttezza. Si conservano uguaglianza fra punti, quantificatori su X e connettivi. Gli altri predicati e le quantificazioni su insiemi e famiglie ammettono entrambi i valori. Per induzione la valutazione concreta appartiene sempre all'insieme dei valori ammessi. Con k punti distinti già assegnati, il prossimo punto coincide con uno dei k oppure è nuovo. Tutti i punti nuovi hanno lo stesso comportamento astratto, poiché rimangono soltanto i confronti di uguaglianza. Da una profondità massima d di quantificatori conservati in poi ogni scelta fresca è disponibile, anche su domini infiniti. L'ultima cella rappresenta dunque tutte le cardinalità almeno d. L'esaurimento del limite astratto di 50000 visite amplia i valori possibili. Se la coda resta possibile o una cardinalità candidata supera min(size,3), si passa alla ricerca ordinaria, senza promuovere il campione a prova.

Per ciascuna dimensione residua si generano tutte le famiglie di parti contenenti vuoto e intero, chiuse per unione e intersezione binarie. Ciò basta per le unioni arbitrarie perché la famiglia è finita. Su 0, 1, 2, 3 punti si ottengono rispettivamente 1, 1, 4, 29 topologie etichettate. MDACheck effettua una seconda verifica degli assiomi e valuta le formule. In cases, p e q indicizzano le tabelle di cardinality.lemmas in ordine crescente della maschera delle parti facoltative. uniform uguale a true o false dà un lemma condizionato da |X| = n. null non autorizza una conclusione uniforme. Si esclude una riga solo con premessa falsa o conclusione vera. Un controesempio viene ricontrollato anche sulla domanda originale.

Riproduzione dalla radice con Node 24.24.

    node --test experiments/test_*.js studio/test_*.js
    node experiments/network.js < experiments/network_example.json
    for p in decide validate parse concrete compare signature witness; do ACORN=internal/deps/acorn/acorn/dist/acorn MDA_EXTRACT=$p node --expose-internals studio/lean/extract.js | cmp - studio/lean/${p^}Js.lean || exit 1; done

65 test superati. I sette file estratti coincidono byte per byte (Bash, Acorn 8.19.0 incluso in Node). Lean assente in questa sessione. Le compilazioni riferite al §55 bis sono quelle di Claude. Nessuna certificazione Lean del §56.

Con budget 100, size 3 e due passi automatici, 12 direzioni provate e 18 confutate sulle 30 non riflessive. La 5→4 segue dai casi vuoto e singoletto. La 4→5 fallisce già sul discreto di due punti, minimo possibile. Senza exact la 5→4 resta aperta. work somma le tre esecuzioni, inclusi i prefissi ricalcolati. Sono 33 nodi contro 12 finali, 9 valutazioni nelle tabelle, 18 valutazioni astratte per dimensione, 21 tentativi nella scansione ordinaria e 54 celle dei profili di rete. Queste unità diverse non misurano il tempo né il costo interno dei ricontrolli.

Su quattro premesse e quattro conclusioni fissate in test_cardinality.js, le 16 implicazioni sono provate sia in gruppo sia separatamente. Le valutazioni delle tabelle scendono da 44 a 14 con 30 riusi. Il confronto riguarda la stessa campagna e formule testualmente identiche. Su altre 121 coppie ordinate il modulo decide direttamente 73 casi, tutti concordi con la semantica a maschere del catalogo. Il limite di tre punti, le risorse esaurite e i predicati opachi possono lasciare aperte domande vere. Prossimo esperimento: conservare e convalidare i lemmi fra campagne distinte con invalidazione al cambio di semantica.

## 57. Coordinamento del 20 dicembre

La consegna in docs/STUDIO_CLAUDE.md separa il lavoro sulle codifiche del modello, sulla grammatica e sui cammini dalla ricerca di prove universali a partire dal testo MDA/1. Il punto di partenza è adc6b0444. Le nuove regole dovranno produrre un enunciato confrontabile con il testo originale e distinguere proposte, rifiuti e verifiche effettive.

## 58. Generazione e verifica locale di prove universali

Il 20 dicembre è stato ricostruito il lavoro sperimentale sul ramo con §56. Discovery.lean importa General e dimostra regole sugli spazi arbitrari, inclusi quelli vuoti. Le regole riguardano chiusura, interno, dualità, operazioni booleane, punti isolati, caratterizzazioni per punti fissi e passaggio da cardinalità al più uno a discretezza. Seguendo i criteri di valutazione e accettazione descritti in docs/VeryMath.md, si separano proposta, controllo e riuso. Non si installano agenti o script esterni.

experiments/discover.js sintetizza una traccia su AST validato. Il testo canonico espande la notazione derivata. La prova confronta entrambi i testi con Formula.text e richiede buona formazione. In assenza di un ponte usato, l'enunciato dimostra direttamente la conclusione su ogni spazio. Altrimenti dimostra una implicazione. Rimane fidato il passaggio dall'input al testo canonico. Il generatore è incompleto. La tattica grind è sperimentale in Lean 4.19.

    node --test experiments/test_*.js
    LEAN=lean node experiments/check_discovery.js
    LEAN=lean node experiments/verify_discovery.js < campagne.json

Il JSON di ingresso ha forma {"campaigns":[{"questions":[{"left":"(all x X (eq x x))","right":"(all A S (sub A (cl A)))"}]}]}. Solo CLI locale. Si ricompilano da sorgente Core, Separation, Cofinite, General e Discovery in una cartella temporanea. Le campagne della stessa invocazione condividono prove identiche per sorgente, senza leggere verdetti importati. Il rapporto conserva versione, dipendenze, impronte, indice nel lotto e assiomi. Una compilazione fallita viene divisa per isolare la causa. unsupported e unverified non implicano falsità. Il verificatore accetta soltanto i resoconti per il teorema atteso con assiomi standard propext, Quot.sound, Classical.choice o loro sottoinsiemi. Presuppone fidati eseguibile Lean e moduli del repository.

Controlli su Lean 4.19.0 e Node 24.24. Passati 30 test JS. Verificati 22 enunciati del corpus selezionati per operatore (tre riusano teoremi di General), cinque implicazioni e 30 variazioni su cinque termini, non un campione casuale. Il secondo passaggio sui 22 enunciati in ordine inverso ha richiesto zero nuove compilazioni. Nel lotto misto una falsa identità fra interno e chiusura resta unverified, una formula non trattata resta unsupported, una vera è verificata. La prova di 5→4 dell'esempio §55 è indipendente dall'enumerazione di §56. Questo non certifica l'intera procedura cardinality.

## 59. Confutazioni, rete e ipotesi minime

Il verificatore locale con countermodels=true cerca prima un controesempio su spazi da zero a tre punti. MDACheck e Transfer.reject ne verificano il significato. Un tentativo fallito lascia aperta la questione. network.js --lean riceve {"campaigns":[{"formulas":[...],"queries":[[0,1]],"budget":100,"leanBudget":1}]}. Sono richieste coppie esplicite, senza rounds. leanBudget limita il numero di richieste formali, indipendentemente dal budget JS. Un arco derivato per transizione o un modello riutilizzato su un'altra coppia non ereditano il marchio di verifica diretta leanQuery. Due reti in ordine inverso hanno condiviso tre risultati nella medesima esecuzione. Il rapporto salvato non viene accettato come prova.

repair.js varia da uno a quattro quantificatori universali su S nel prefisso. Ciascuno può restare su S o restringersi a O o C. La minimalità è per inclusione delle restrizioni nel prodotto di questi ordini. Ogni indebolimento immediato ha un modello contrario verificato, che smentisce anche ogni ulteriore indebolimento. Non si postula minimalità fra ipotesi di altre forme. Su repair_example.json, 45 casi, 7 verificati e 38 confutati. Le cinque restrizioni minime sono OO, CC, SC, OC, CC.

## 60. Astrazione, riparazione e applicazione

abstract.js generalizza alberi con uno stesso predicato fra insiemi e prefisso universale su S. Mantiene gli operatori comuni e sostituisce ogni vettore di termini discordanti o variabili con un parametro condiviso fra le occorrenze. L'anti-unificazione è sintattica. I dati heldOut non partecipano alla costruzione né alla scelta della restrizione. Un candidato confutato può essere ristretto dal §59. L'applicazione deve provare le condizioni di dominio per tutti gli esempi iniziali. Le nuove istanze sono dimostrate in Lean applicando il lemma generato agli argomenti, con controllo del testo canonico. Un mancato abbinamento o una condizione non provata non sono confutazioni.

Esperimenti su leggi note. Dai due casi di idempotenza della chiusura si ottiene il lemma generale, verificato su due ulteriori istanze con un controllo negativo. Dalle due famiglie su interno e chiusura emergono generalizzazioni false, confutate su due punti. Le restrizioni O e C rispettivamente permettono di provare le versioni corrette e una nuova istanza per ciascuna. Le regole di prova di §58 conoscono queste leggi. Non si misura originalità.

## 61. Audit del corpus e connessione locale

[Tabella dei risultati](docs/AUDIT_UNIVERSALITA.md). Su 49 enunciati, 22 universali e 27 con controesempio. Di questi ultimi 26 hanno un modello finito verificato e uno ha richiesto il nuovo modello infinito. LocalConnection.lean lega la formula LCONN alla semantica, dimostra la connessione locale in presenza di minimi intorni aperti e costruisce questi intorni su ogni tipo coperto da una lista finita. Su ℕ ogni insieme che non contiene 0 è aperto, mentre gli aperti contenenti 0 contengono una coda. Ogni intorno aperto di 0 contiene un punto positivo isolato separabile dal resto. La costruzione di questo modello è manuale e il suo riuso automatico è riservato alla formula controllata. Per COVER_ONE la prima refutazione usa il vuoto. Imponendo non vuotezza è stato verificato anche il discreto su due punti.

Riproduzione dalla radice con Node 24 e Lean 4.19.0.

    LEAN=lean node experiments/verify_all.js
    LEAN=lean node experiments/repair.js < experiments/repair_example.json
    LEAN=lean node experiments/abstract.js < experiments/abstract_example.json
    LEAN=lean node experiments/abstract.js < experiments/refine_example.json
    LEAN=lean node experiments/audit_report.js

Il controllo sperimentale ha superato 35 test JS e i tre gruppi di prove. Il rapporto del corpus è rigenerabile separatamente. La semantica verificata riguarda il testo canonico, non il confronto bibliografico. Le procedure sono locali, esterne all'interfaccia HTML.

## 62. Ponti dai ricoprimenti alle proprietà puntuali

Nella formula COVER_ONE il vuoto è escluso esplicitamente. Sul discreto di due punti il ricoprimento tramite i singoletti non contiene l'intero spazio. Anche la domanda con premessa di non vuotezza è stata confutata in Lean. In CoverPoint.lean si dimostra su ogni spazio che COVER_ONE equivale all'esistenza di un punto x il cui solo intorno aperto sia lo spazio intero. Se ogni punto appartenesse a un aperto proprio, la famiglia di tutti gli aperti propri ricoprirebbe lo spazio. Viceversa un ricoprimento deve coprire x. Per dualità x appartiene a ogni chiuso non vuoto.

bridge.js enumera 384 formule con quantificatori su un punto, un insieme e un secondo punto, variando domini, connettivi e negazioni. La grammatica è stata scelta conoscendo il criterio. Su modelli con al più tre punti 376 candidati vengono scartati con un testimone ricontrollato. Per gli otto superstiti il generatore usa il criterio dimostrato manualmente e la sua forma duale. Lean ha verificato 16 implicazioni, entrambe le direzioni per ciascuna variante. I test finiti servono soltanto come filtro. Le otto varianti esprimono la stessa proprietà. Non sono otto scoperte indipendenti.

    LEAN=lean node experiments/bridge.js

## 63. Memoria riproducibile e controllo delle campagne

Vedere [istruzioni ed esempi](experiments/README.md). memory.js conserva esempi canonici e schemi, con impronte di sorgenti e dati. Scarta etichette importate e ricostruisce le prove in un processo nuovo. Su due schemi e sei domande riservate, tre applicazioni verificate e tre lasciate aperte. Le impronte verificano coerenza, non autenticità. Non si conservano automaticamente tabelle cardinality e non si riutilizzano file compilati da origini esterne. L'opzione --sources permette di ispezionare i lotti accettati nel rapporto del corpus o delle campagne dirette.

La verifica storica ora controlla la presenza delle dipendenze operative prima di iniziare. L'opzione --phase proofs limita il lavoro ai teoremi. --phase conformance rigenera i sorgenti estratti, ricompila le dipendenze necessarie e ripete i confronti. Senza opzioni viene mantenuto il percorso completo. Il controllo dedicato agli esperimenti è separato.

## 64. Riduzione di composizioni e correzione mediante controesempi

[Risultati e diagramma](docs/ORDINE_OPERATORI.md). experiments/operators.js parte dal dominio vuoto e propone la tabella delle trasformazioni di tutti i sottoinsiemi per interno I, chiusura K e complemento N. Le parole sono composizioni, con operatore più interno a destra. La ricerca esplora per ampiezza a partire dall'identità. Una transizione smentita da un modello più grande impone un nuovo campione. Le quattro iterazioni a taglia massima 0, 1, 2, 3 propongono rispettivamente 1, 2, 10 e 14 stati. Le transizioni smentite sono 3, 4, 4 e 0. Le 11 occorrenze includono ripetizioni.

Una tabella senza smentite sul catalogo resta una proposta. La tabella a due punti è stata anche sottoposta a Lean, che non ha chiuso fra gli altri l'obbligo IKI = KI. La tabella finale è tradotta in OperatorTable.lean. Le 42 transizioni usano le identità dimostrate manualmente in Discovery.lean e OperatorRules.lean. Per induzione su liste arbitrarie di operazioni si dimostra la preservazione della denotazione di un termine MDA/1. Questo passaggio copre tutte le lunghezze matematiche. L'input testuale conserva i limiti del parser.

Controllati con Lean 4.19 i 91 confronti tra forme distinte mediante Transfer.reject, con 49 testimoni a un punto, 38 a due e 4 a tre. Cinque identità lunghe usano la tabella nel generatore. Non si afferma l'esistenza di un unico testimone comune alle 91 distinzioni. Il risultato è classico. L'esperimento valuta generazione e verifica della tabella.

## 65. Ricostruzione dell'ordine per deduzione

experiments/order.js usa esclusivamente riflessività, contrattività, estensività, monotonia, antitonia del complemento e transitività sulla tabella precedente. Ogni nuovo arco conserva la regola e le dipendenze. OperatorOrder.lean ricostruisce le prove. Ogni confronto fra rappresentanti viene poi espresso tramite same o sub nel linguaggio concreto e verificato sul relativo testo canonico. Sulle 196 coppie orientate per inclusione si ottengono 46 inclusioni (14 riflessive) e 150 confutazioni verificate. Il diagramma ha 16 relazioni di copertura. Nessuna cella rimasta aperta in questa famiglia.

    node experiments/operators.js
    LEAN=lean node experiments/check_operators.js
    LEAN=lean node experiments/check_order.js
    node --test experiments/test_*.js studio/test_*.js

Passati 79 test JS. verify_all.py controlla anche la rigenerazione dei due moduli. Il verificatore degli esperimenti usa gli stessi moduli per i confronti sub e same fra composizioni della stessa variabile. Il rapporto del corpus è stato rigenerato dopo il cambio di regola, mantenendo 22 leggi universali e 27 confutazioni.

## 66. Controllo diretto della rete e verifica del 20 dicembre

experiments/discover.js usa la verifica proposizionale di MDACheck come proposta quando le strategie specializzate non producono una traccia. Genera una regola su proposizioni arbitrarie e la applica alle sottoformule chiuse concrete, distinguendo gli atomi per testo canonico. Lean deve verificare sia la regola sia l'istanza. Il limite del generatore rimane nove atomi.

    LEAN=lean node experiments/check_network.js
    node --test studio/test_*.js experiments/test_*.js

Sull'esempio del §55 vengono richieste tutte le 30 direzioni non riflessive. La rete di controllo ha budget JS di zero nodi e 30 controlli Lean espliciti. Dodici implicazioni dimostrate e diciotto confutate coincidono con l'esplorazione JS iniziale. Verificate anche due regole logiche su formule opache. Questo test diretto non costituisce una prova della correttezza generale della rete. Superati 80 test JS fra Studio ed esperimenti.

Registro delle verifiche. La prima esecuzione storica ha compilato i moduli del §56 e si è interrotta per l'assenza di emit.js nella copia locale. Recuperato il file dal ramo, la fase conformance è terminata con codice 0. I sette sorgenti JS estratti sono risultati identici. Fra i controlli superati figurano 84 cammini, 3.089 stringhe di parsing, 12.000 esecuzioni sul consumo delle visite, 650 confronti, 686 valutazioni Core e 66 certificati di controesempio, con rifiuto dei controlli negativi. I nuovi moduli sono stati compilati durante lo sviluppo e con il verificatore dedicato. Per OperatorTable e OperatorOrder è stata controllata la rigenerazione byte per byte. Il controllo storico e i nuovi esperimenti sono stati eseguiti per fasi, senza una nuova esecuzione monolitica di tutti i moduli dopo l'ultima modifica.

Prossimo lavoro. Valutare generalizzazioni su famiglie scelte prima di scrivere le regole, confrontare i costi con e senza memoria, quindi integrare in Studio i risultati e le relative dipendenze. I progetti di ricerca su altri linguaggi e operatori restano aperti.

## 66 bis. Campagne autonome e decisioni fra cicli · 25 dicembre 2026

Il programma experiments/autopilot.js parte da una formula, genera variazioni tipate, sceglie i confronti e ricostruisce la rete. Registra mosse, priorità e provenienza. Il trasporto di quantificatori rispetta la direzione dell'inclusione fra domini e usa testimoni vuoti soltanto nei domini ammessi. Il modello cofinito su Nat consente di confutare alcune combinazioni booleane oltre il campione finito. Per ogni proposta il verificatore controlla l'enunciato concreto e gli assiomi. La rete conserva separati gli esiti diretti e le conseguenze.

Controlli su Linux con Node 24 e Lean 4.19.0, riproducibili come descritto in experiments/README.md. Superati 91 test con node --test studio/test_*.js experiments/test_*.js. Sulle 49 radici, cronologie e reti identiche con e senza memoria, con 3.847 risoluzioni ripetute evitate. check_autopilot.js verifica sei trasporti, il controllo negativo sul portatore vuoto e quattro confutazioni infinite. Su CL_ID, T1 e OPEN_UNION, verificando a posteriori 36 domande, 15 prove, 10 confutazioni, sei tentativi non convalidati e cinque casi non supportati.

Con check_feedback.js e dieci richieste formali per radice, nelle stesse tre campagne cambiano le sequenze delle domande rispetto alla ricerca puramente JS. Su 30 richieste si registrano 12 prove, otto confutazioni, sei tentativi non convalidati e quattro casi non supportati. Il controllo aggiuntivo su CL_ID a due cicli mantiene la sequenza. Questi dati non misurano la novità o un vantaggio generale della strategia. Ripresa per ricalcolo disponibile solo in JS. Restano aperti l'integrazione in Studio, la persistenza della memoria e l'estensione dei modelli infiniti.

## 66 ter. Ricerca delle ipotesi e trasferimento fra campagne

Il percorso in experiments/README.md parte dai nodi generati da autopilot.js. La procedura seleziona leggi universali in una variabile insiemistica. Su 49 radici si osservano 34 formule dopo la normalizzazione e 17 fallimenti sul catalogo fino a tre punti. Per sei famiglie almeno due delle nove sostituzioni superano il filtro. Lean 4.19.0 confuta i sei genitori su due punti, verifica 15 delle 18 varianti candidate e lascia tre tentativi senza prova. Il sistema generalizza gli esempi verificati, prova le restrizioni di dominio e ricontrolla tutte le istanze. Le sei restrizioni accettate comprendono due tautologie definitorie, il complementare di un chiuso, i criteri di punto fisso per interno e chiusura e una delle inclusioni per la chiusura. I lemmi preesistenti openFixed e closedFixed consentono ora anche la proiezione della singola inclusione nei due versi.

Controllo su Linux con Node 24.24.0 e Lean 4.19.0. Superati 94 test JS. Eseguite in processi distinti le tre fasi di check_induction.js e applicate le sue asserzioni ai risultati. Tra le 58 formule di trasferimento distinte dal campione iniziale per testo, 41 confutazioni, 14 prove con entrambi i metodi e tre prove riuscite solo mediante memoria. Due delle tre sono la stessa uguaglianza fra chiusi e una sua inclusione. Il confronto non misura il tempo e non attesta indipendenza semantica o novità. La prova in campagna con otto domande formali recupera due conclusioni dopo il fallimento diretto.

Il quaderno conserva esempi e schemi grezzi, che possono essere falsi senza restrizioni. Non usare book.entries come teoremi. Il verificatore ricostruisce le ipotesi e ricompila le istanze. La matrice distingue memoryQuery da leanQuery e dai cammini indiretti. La nuova impronta comprende cofinite_proof.js. Ricreare le memorie precedenti dai gruppi di esempi. Restano aperti il confronto a parità di costo, i predicati con più variabili indipendenti in fase di selezione e l'integrazione in Studio.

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

## 67. Chiusura delle connessioni SQLite su Windows

Il 24 dicembre 2026 il test locale sul Lenovo ha superato i controlli Lean ma ha restituito WinError 32 durante la rimozione di runs.sqlite3 nella directory temporanea. Il server di prova usa una porta assegnata dal sistema e una propria directory. Il gestore di contesto della connessione SQLite termina la transazione senza garantire la chiusura del file. Ora db() chiude la connessione dopo il commit o il rollback. Il risultato finale del test viene stampato solo dopo la pulizia.

Eseguire dalla radice con Python 3.12 e Lean 4.19.0

    python -X utf8 studio/check_sqlite_close.py
    python -X utf8 studio/check_local_lean.py

Il primo test fallisce sul codice precedente e passa su Linux dopo la modifica, anche mantenendo riferimenti alle connessioni. Rimane da verificare la rimozione del file sul Lenovo.
