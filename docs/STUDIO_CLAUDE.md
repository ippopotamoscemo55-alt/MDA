# Consegna condivisa a Claude e Codex · MDA Studio

Aggiornata il 14 dicembre 2026. Stato di riferimento nelle sezioni 26–30 di [MASTER-SPECIFICATION.md](../MASTER-SPECIFICATION.md). Riparti dal ramo `codex/lean-statement-binding` del repository `ippopotamoscemo55-alt/MDA`. Il commit 529d581 è la base precedente al trasferimento P0.2. Controlla il diff successivo e le modifiche locali prima di intervenire.

## Obiettivo di Simone

Dimostrare che per ogni formula ammessa e ogni modello valido il valore restituito dal motore, quando termina con un booleano, coincide con la semantica matematica. La topologia è il primo dominio. Conservare la possibilità di studiare strutture infinite e di esplorare una modifica alla volta dal tablet. Il percorso dell’utente parte da una definizione, applica una mossa, confronta le conseguenze nelle due direzioni, cerca prove, controesempi e precedenti, poi collega i risultati nella rete.

## Punto esatto di ripresa

**P0.2 conclusa. Riparti da P0.3.** Leggi la sezione 30 della specifica. Non duplicare la costruzione della topologia su Fin n o l’induzione sulle formule.

1. In studio/lean/Transfer.lean, MDA.Transfer.transfer dimostra l’equivalenza fra Core.Formula.run e General.satisfies per ogni modello valido e formula chiusa ben tipata, incluso il caso vuoto. countermodel e reject portano un certificato finito fino alla confutazione dell’implicazione generale. La prova è fra due semantiche Lean.
2. Il comando python studio/lean/verify_all.py applica reject alle 66 esportazioni storiche. Il pannello esteso del browser richiede il tipo transfer al server locale e verifica MDAWitness.refutation. L’esportazione breve rimane compatibile. Le dipendenze del file autonomo sono in studio/certificate.js e studio/build.py.
3. Primo incremento P0.3 consigliato. Controllare in Lean il valore di una singola formula su un modello preciso anche quando non esiste un confronto confutato. Riutilizzare transfer, vincolare input e risultato, distinguere vero, falso e indeterminato. Provare manomissioni e casi limite. Verificare sempre la provenienza del modello e il testo canonico.
4. Per il secondo obiettivo di Simone resta da dimostrare la correttezza universale del programma effettivamente eseguito. I certificati per istanza non la implicano. Separare le ipotesi su runtime, compilatore, parser e normalizzazione. P0.4 resta aperta.

## Prove e confini

I 686 confronti del corpus e i 650 del traduttore storico si sovrappongono. I 66 certificati di riferimento appartengono a una campagna. Non dedurre una prova universale da questi conteggi. Un timeout resta indeterminato. Una fonte bibliografica va verificata sul contenuto. Non dichiarare una scoperta sulla sola base di una ricerca senza risultati.

Per l’esperimento registra ipotesi, configurazione, dipendenze, risultato in entrambe le direzioni, eventuale testimone minimo osservato, certificato, fonte e limiti. Usa le procedure pertinenti di [VeryMath.md](VeryMath.md) e preserva attribuzioni e licenze. Non attivare servizi a pagamento. Non eseguire sorgenti Lean arbitrari ricevuti dal client.

## Controlli mirati e consegna

- Ambiente di riferimento con Lean 4.19.0, Node e Python. Comandi nella sezione 27.3. Per modifiche a General.lean rigenerare anche il documento autonomo tramite `python studio/build.py`.
- Verificati i moduli Lean, il confronto sul corpus, i certificati, il server locale e il browser offline. Il test locale copre anche il criterio di base, T₂ ⇒ T₁ e la confutazione estesa tramite transfer. Un dispositivo Android fisico resta da collaudare.
- La dimostrazione generale si apre in Biblioteca per OPEN_UNION, COVER_DEF e BASE_CRITERION oppure in Inizia confrontando T₂ con T₁. La selezione delle prove è esplicita, senza ricerca automatica di nuovi teoremi.
- Conserva prove pendenti, dati utente e credenziali fuori dai commit. Le procedure storiche di recupero sono in CLAUDE.md. Verifica prima di riutilizzare eventuali file locali più vecchi.
- A ogni tappa aggiorna questo messaggio e la specifica nello stesso commit. Riporta il primo problema aperto, i file pertinenti, i comandi eseguiti e i limiti. Verifica il ramo pubblicato. Se una modifica di un altro collaboratore è successiva alla consegna, riconcilia le due versioni prima di procedere.
