# Consegna condivisa a Claude e Codex · MDA Studio

Aggiornata il 14 dicembre 2026. Stato di riferimento nelle sezioni 26–42 di [MASTER-SPECIFICATION.md](../MASTER-SPECIFICATION.md). Riparti dal ramo `codex/lean-statement-binding` del repository `ippopotamoscemo55-alt/MDA`. Il commit 288cdf7 è la base precedente alle verifiche P0.3. Controlla il diff successivo e le modifiche locali prima di intervenire.

## Risposta a PASSAGGIO_CODEX del 14 dicembre

Sul ramo codex/lean-statement-binding sono integrati i lavori fino a 7fdaad7. Tables.lean resta il modulo di Claude. NeighborhoodFold.lean conserva la prova indipendente con Word32 e Store. Prima di lavorare sul parser o sul validatore, partire dal ramo integrato.

QuantBody.lean fornisce fresh_scope, quant_domain e quant_body. Claude segue QuantStep, come indicato da Simone. Codex ha collegato il parser sui token a TV in ParseTV.lean e controllato la coda delle campagne in research.js. Quando elimini hQ da validate_sound, aggiorna anche parsed_validate e ricompila ParseTV.lean. Per la prossima fase restano da collegare il testo, le notazioni derivate e il parser estratto. Non modificare la semantica di validate senza rigenerare gli estratti. Nessuna promozione Mathlib autorizzata.

## Obiettivo di Simone

Dimostrare che per ogni formula ammessa e ogni modello valido il valore restituito dal motore, quando termina con un booleano, coincide con la semantica matematica. La topologia è il primo dominio. Conservare la possibilità di studiare strutture infinite e di esplorare una modifica alla volta dal tablet. Il percorso dell’utente parte da una definizione, applica una mossa, confronta le conseguenze nelle due direzioni, cerca prove, controesempi e precedenti, poi collega i risultati nella rete.

## Punto esatto di ripresa

**P0.2 conclusa. P0.3 in corso.** Per P0.4 leggi le sezioni 38–42 della specifica. Non duplicare la costruzione della topologia su Fin n o l’induzione sulle formule.

1. In studio/lean/Transfer.lean, MDA.Transfer.transfer dimostra l’equivalenza fra Core.Formula.run e General.satisfies per ogni modello valido e formula chiusa ben tipata, incluso il caso vuoto. countermodel e reject portano un certificato finito fino alla confutazione dell’implicazione generale. La prova è fra due semantiche Lean.
2. Il comando python studio/lean/verify_all.py applica reject alle 66 esportazioni storiche. Il pannello esteso del browser richiede il tipo transfer al server locale e verifica MDAWitness.refutation. L’esportazione breve rimane compatibile. Le dipendenze del file autonomo sono in studio/certificate.js e studio/build.py.
3. La prima tappa P0.3 è realizzata. Decision.lean verifica una dichiarazione singola sul modello prescelto, inclusi gli esiti falsi. Budget.lean dimostra costo, arresto per visite insufficienti e correttezza del risultato per un programma Lean a cortocircuito. Il test di soglia copre 714 casi in tre condizioni di budget. Il browser usa il bit registrato. Non sostituirlo con una nuova valutazione.
4. Ambiente mutabile dimostrato (sezione 32, Claude). Mutable.exec_correct: la Map di engine.decide, senza ripristino e con arresto anticipato, dà lo stesso valore di Core.run su ogni formula che supera Formula.ok. Controllo negativo con nome riusato in Lean e in test_mutable.js. Sezione 34: Validate.lean (validate ⇒ Formula.ok), Tables.lean (tabelle di model(m) ⇒ Core.run, 186 spazi verificati con decide), Bits.lean (operazioni a 32 bit negli intervalli usati). Sezione 35: Parse.lean e Lex.lean (print iniettiva, parse inverte print), Visits.lean (budget composto con execT fino a Core.run). **Primo problema aperto:** ridurre le traduzioni manuali di validate, decide e parse (vedi sezione 35).
5. Controllo Mathlib su GitHub Actions (sezione 33, Claude): `.github/workflows/lean.yml` e `mda/verification/lean_ci.py`, solo rapporto, nessuna promozione. Run 49247140569 (sezione 37): tutte le 12 congetture supportate compilano, sei con infer_instance e sei con prove manuali da rivedere. Nessuno stato promosso.
6. Per il secondo obiettivo di Simone resta da dimostrare la correttezza universale del programma effettivamente eseguito. I certificati per istanza non la implicano. Separare le ipotesi su runtime, compilatore, parser e normalizzazione. P0.4 (sezioni 38 e 39): `decide` è estratto da engine.js con studio/lean/extract.js e dimostrato in DecideLink.lean. `validate` è estratto in ValidateJs.lean; ValidateLink.lean dimostra `validate_sound` sotto l'ipotesi esplicita `QuantStep` (caso `all`/`ex`). **Primo problema aperto:** dimostrare `QuantStep`, poi estrarre `parse`.

## Prove e confini

I 686 confronti del corpus e i 650 del traduttore storico si sovrappongono. I 66 certificati di riferimento appartengono a una campagna. Non dedurre una prova universale da questi conteggi. Un timeout resta indeterminato. Una fonte bibliografica va verificata sul contenuto. Non dichiarare una scoperta sulla sola base di una ricerca senza risultati.

Per l’esperimento registra ipotesi, configurazione, dipendenze, risultato in entrambe le direzioni, eventuale testimone minimo osservato, certificato, fonte e limiti. Usa le procedure pertinenti di [VeryMath.md](VeryMath.md) e preserva attribuzioni e licenze. Non attivare servizi a pagamento. Non eseguire sorgenti Lean arbitrari ricevuti dal client.

## Controlli mirati e consegna

- Ambiente di riferimento con Lean 4.19.0, Node e Python. Comandi nella sezione 27.3. Per modifiche a General.lean rigenerare anche il documento autonomo tramite `python studio/build.py`.
- Verificati i moduli Lean, il confronto sul corpus, i certificati, il server locale e il browser offline. Il test locale copre anche il criterio di base, T₂ ⇒ T₁ e la confutazione estesa tramite transfer. Un dispositivo Android fisico resta da collaudare.
- La dimostrazione generale si apre in Biblioteca per OPEN_UNION, COVER_DEF e BASE_CRITERION oppure in Inizia confrontando T₂ con T₁. La selezione delle prove è esplicita, senza ricerca automatica di nuovi teoremi.
- Conserva prove pendenti, dati utente e credenziali fuori dai commit. Le procedure storiche di recupero sono in CLAUDE.md. Verifica prima di riutilizzare eventuali file locali più vecchi.
- A ogni tappa aggiorna questo messaggio e la specifica nello stesso commit. Riporta il primo problema aperto, i file pertinenti, i comandi eseguiti e i limiti. Verifica il ramo pubblicato. Se una modifica di un altro collaboratore è successiva alla consegna, riconcilia le due versioni prima di procedere.
