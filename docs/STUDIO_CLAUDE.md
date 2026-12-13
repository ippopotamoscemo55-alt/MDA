# Consegna a Claude Code · MDA Studio

Simone vuole un’applicazione che lavori autonomamente sui suoi input. Dai priorità al percorso di utilizzo dal tablet e da GitHub. L'atlante Lab 02 rimane un esperimento di riferimento. L'app attuale è MDA Studio, nel ramo codex/lean-statement-binding del repository ippopotamoscemo55-alt/MDA.

Prima di cambiare ramo salva separatamente il lavoro Lean non ancora pubblicato e controlla i file non tracciati. Usa un worktree nuovo come spiegato in CLAUDE.md. Leggi studio/README.md. Evita di sovrascrivere database, credenziali o prove pregresse. Non attivare servizi a pagamento. Il ramo master contiene il collegamento per avviare lo Studio. Non cambiare il ramo di destinazione senza aggiornare e verificare anche quel collegamento.

## Cosa c'è

- studio/engine.js implementa il linguaggio MDA/1, i generatori di insiemi e proposizioni a ricorsione anche mutua, le riscritture su sottoformule, l'esplorazione in ampiezza, la deduplicazione sintattica, la semantica dei modelli finiti e i controesempi nelle due direzioni. I generatori hanno come caso base il parametro, non sono definizioni per minimo punto fisso.
- studio/app.js, layout.html e style.css gestiscono l'editor, la compilazione guidata, la mappa, la riapertura di un nodo come nuova radice, la cronologia e Crossref. Esegui python3 studio/build.py dopo ogni modifica a queste sorgenti o a engine.js, poi pubblica anche studio/MDA-Studio.html. Non modificare direttamente il file generato.
- studio/server.py e runner.js eseguono il ciclo in background. L'archivio SQLite è separato da database/mda.db. Il file HTML usa un Web Worker. La ricerca remota dei riferimenti usa solo una query visibile e facoltativa. Le schede Crossref non sono prove.
- In locale sono passati 115 test Python disponibili (cinque sottocasi e un avviso di deprecazione) e sette test Node. Controllate le sei proprietà di riferimento sulle 186 classi. In Chromium sono stati provati avvio locale e server, grafico, esportazione e importazione, ripartenza da un figlio, domanda T₀ ⇒ T₁, ricerca bibliografica automatica e persistenza. Una ricerca di 200 nodi ha terminato il lavoro dopo la chiusura della pagina, poi è stata riletta dopo il riavvio del server. Il comando postStartCommand è stato collaudato localmente. Restano da verificare la creazione e la porta nel Codespace reale dell'utente, il browser Android e l'integrazione Lean.

## Prossimo lavoro richiesto

1. Riproduci la suite completa e i test in studio/README.md. Rivedi parser, scoping, budget, operatori e riscritture. Verifica gli esiti indeterminati, il dominio vuoto e il rischio che un'implicazione risulti vera per vacuità.
2. Crea un adattatore tra MDA/1 e Lean iniziando da un sottoinsieme esplicitamente supportato. Le formule non supportate devono restare tali. Verifica tipo atteso, dipendenze, assiomi e identità della formula, mai il solo codice di uscita. Recupera le prove precedenti senza ridurre le protezioni di mda/verification/lean.py. Testa almeno un caso negativo.
3. Progetta la registrazione delle derivazioni in MDA con provenienza, hash e stato epistemico, inizialmente su una copia SQLite. Mantieni distinti test finiti, prove informali, certificazioni Lean e letteratura. Evita la promozione automatica basata sul solo profilo.
4. Sviluppa l'estensione del linguaggio secondo le esigenze di Simone. Un primo obiettivo è rappresentare funzioni e controimmagini tra due spazi, poi la continuità. Non dichiarare universale una ricerca limitata alle topologie finite. Non introdurre servizi a consumo o l'esecuzione di input arbitrari.
5. Consegna a Codex un ramo, i commit, una demo eseguibile, il registro delle verifiche reali e docs/PASSAGGIO_CODEX.md. Prima di concludere prova la procedura dal punto di vista dell'utente.
