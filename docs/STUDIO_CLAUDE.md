# Consegna condivisa a Claude e Codex · MDA Studio

Aggiornata il 14 dicembre 2026. Stato di riferimento nelle sezioni 26–29 di [MASTER-SPECIFICATION.md](../MASTER-SPECIFICATION.md). Riparti dal ramo `codex/lean-statement-binding` del repository `ippopotamoscemo55-alt/MDA`. Il commit 63d7141 è la base precedente alla semantica generale. Controlla il diff successivo e le modifiche locali prima di intervenire.

## Obiettivo di Simone

Dimostrare che per ogni formula ammessa e ogni modello valido il valore restituito dal motore, quando termina con un booleano, coincide con la semantica matematica. La topologia è il primo dominio. Conservare la possibilità di studiare strutture infinite e di esplorare una modifica alla volta dal tablet. Il percorso dell’utente parte da una definizione, applica una mossa, confronta le conseguenze nelle due direzioni, cerca prove, controesempi e precedenti, poi collega i risultati nella rete.

## Punto esatto di ripresa

**P0.2 è in corso.** Il prossimo lavoro è costruire in Lean la topologia su Fin n associata a un modello finito valido e trasferire l’appartenenza agli aperti e ai chiusi. Non ripartire da una seconda sintassi. Leggi solo le definizioni coinvolte.

1. In studio/lean/Core.lean la sintassi comune usa Term, Atom e Formula. Space.valid verifica gli aperti codificati. Core.correct riguarda l’interprete Lean su maschere. MDA.Core.on_space in Extensional.lean e interpreta i termini punto per punto.
2. In studio/lean/General.lean, MDA.General.satisfies interpreta gli stessi alberi su MDA.Space X definito in Separation.lean, anche se X è vuoto o infinito. La prova di separazione, l’esempio cofinito e tre risultati sulle famiglie sono già collegati a questa semantica.
3. In studio/lean/Encoding.lean sono disponibili roundtrip, inverse, families, family_unique e union_transfer. La codifica è non computabile e serve alle prove. Usare l’equivalenza per quantificare su tutte le famiglie senza costruirle nel browser.
4. Per costruire gli aperti su Fin n, una strada è definirli come unioni di aperti codificati. Dimostrare anche la reciproca sfruttando la finitezza degli aperti disponibili. Trasferire il complemento, poi gli ambienti e ciascun costruttore. Concludere con un teorema per formule chiuse ben tipate. Includere il caso n = 0 e domini vuoti.
5. P0.3 rimane separato. Va dimostrata la corrispondenza con l’eseguibile o va introdotto un percorso autorevole derivato dal nucleo, dichiarando cosa rimane esterno. P0.4 riguarda parser, espansione, sostituzioni e normalizzazione. Nessuno dei due è concluso.

## Prove e confini

I 686 confronti del corpus e i 650 del traduttore storico si sovrappongono. I 66 certificati di riferimento appartengono a una campagna. Non dedurre una prova universale da questi conteggi. Un timeout resta indeterminato. Una fonte bibliografica va verificata sul contenuto. Non dichiarare una scoperta sulla sola base di una ricerca senza risultati.

Per l’esperimento registra ipotesi, configurazione, dipendenze, risultato in entrambe le direzioni, eventuale testimone minimo osservato, certificato, fonte e limiti. Usa le procedure pertinenti di [VeryMath.md](VeryMath.md) e preserva attribuzioni e licenze. Non attivare servizi a pagamento. Non eseguire sorgenti Lean arbitrari ricevuti dal client.

## Controlli mirati e consegna

- Ambiente di riferimento con Lean 4.19.0, Node e Python. Comandi nella sezione 27.3. Per modifiche a General.lean rigenerare anche il documento autonomo tramite `python studio/build.py`.
- Verificati i moduli Lean, il confronto sul corpus, i certificati, il server locale e il browser offline. Il test locale copre anche il criterio di base e T₂ ⇒ T₁. Un dispositivo Android fisico resta da collaudare.
- La dimostrazione generale si apre in Biblioteca per OPEN_UNION, COVER_DEF e BASE_CRITERION oppure in Inizia confrontando T₂ con T₁. La selezione delle prove è esplicita, senza ricerca automatica di nuovi teoremi.
- Conserva prove pendenti, dati utente e credenziali fuori dai commit. Le procedure storiche di recupero sono in CLAUDE.md. Verifica prima di riutilizzare eventuali file locali più vecchi.
- A ogni tappa aggiorna questo messaggio e la specifica nello stesso commit. Riporta il primo problema aperto, i file pertinenti, i comandi eseguiti e i limiti. Verifica il ramo pubblicato. Se una modifica di un altro collaboratore è successiva alla consegna, riconcilia le due versioni prima di procedere.
