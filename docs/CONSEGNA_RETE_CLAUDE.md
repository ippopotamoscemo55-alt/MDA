> **Sezione 21** · L’app si apre su Inizia. Eseguire anche i test del percorso guidato contenuti in studio/check_browser.py.

> **Sezione 20** · Il corpus è ora di 49 schede con 15 radici eseguibili. Leggere la sezione 20 di [MASTER-SPECIFICATION.md](../MASTER-SPECIFICATION.md) per i limiti delle famiglie e le ipotesi del teorema sui quantificatori. Le note successive documentano le versioni precedenti.

> **Aggiornamento del 14 dicembre 2026** · La sezione 19 di [MASTER-SPECIFICATION.md](../MASTER-SPECIFICATION.md) aggiorna il quadro storico qui sotto. Il corpus comprende ora 45 schede e 13 radici eseguibili. Sono disponibili la prova sugli intorni minimi, le proprietà delle maschere e la ripresa tra ricerche. Eseguire anche `python studio/lean/verify_all.py`.

# Stato verificato al 14 dicembre 2026

La sezione seguente aggiorna la consegna storica. [Specifica](../MASTER-SPECIFICATION.md) · [Materiali VeryMath](VeryMath.md) · [Architettura](ARCHITETTURA_MDA.md)

## Ripresa

La specifica proviene da master 40fe555. Il ramo di lavoro partiva da 3603d82, con 80 commit esclusivi contro 3 su master. Il vecchio core Python e il database di master restano separati. La versione di sviluppo usa mda/, SQLite e Studio. Recuperati da workspace i due documenti assenti dal ramo. Database invariato. L’HTML allegato era identico a quello iniziale.

Il programma rigenera campagne e verifica controesempi offline. Rimangono distinti 1.639 nodi editoriali, 2.128 ponti, 1.022 cambiamenti e 25 schede di attività. BASE-M4-V100 → BASE-M12-V20 manca della destinazione. Conservare il riferimento finché una fonte non identifica il nodo. Le 92 ricerche del 13 dicembre contengono 44 configurazioni distinte per serializzazione. Preservati identificativi, date e configurazioni, eliminati i verdetti importati. Il ricalcolo ha riprodotto formule e profili di 1.752 righe, con 875 testimoni direzionali, incluse ripetizioni.

## Corpus e limiti

| Radici | Interpretazione operativa |
|---|---|
| T0, T1, T2, T3, T4, CONN | Proprietà eseguibili. T3 e T4 includono T1. |
| CHIU, INT, FRON, DER, ISOL, DENS | Identità e caratterizzazioni eseguibili su uno spazio. |
| TOP, BASE, SUBB, FINE | Servono famiglie di insiemi o più topologie. TOP è implicita nel generatore. |
| INTO, SUBS | Si possono espandere singole clausole mediante interno e intersezione. Mancano oggetti autonomi per sistemi di intorni e sottospazi. |
| NUM1, NUM2, SEPA, COMP | Numerabilità o coperture. Il banco finito non discrimina le nozioni generali. |
| CONT, OMEO, INIZ, FINA, PROD, METR | Servono funzioni, più spazi, prodotti o valori numerici. |
| SIMM, NUCL, INVI, SCOM, NFUN, GNUC, PPRO, BSIM, PCON, ISCA, NBLO, PDIC | Radici sperimentali da tipizzare singolarmente prima di assegnare semantica e collegamenti. |

Le 29 formule guidate includono 19 aggiunte, di cui tre leggi di chiusura. Sono formule tipate, senza attestazione automatica di equivalenza alla letteratura. La normalità completa senza T1 non è etichettata T5. La risolvibilità richiede due densi disgiunti, senza clausola di non vacuità. Si include lo spazio vuoto. L’editor propone sostituzioni locali, scambio di quantificatori diversi e aggiunta o rimozione di operatori. Ogni anteprima ricompila la formula. Le configurazioni conservano sino a 64 modifiche manuali ricostruite al caricamento. Vedi il [manuale](../studio/README.md).

## Verifiche e prossime dipendenze

Eseguire dalla radice con Node, Python, Chromium e Lean 4.19.0 disponibili.

```sh
python studio/build.py
python -m pytest -q
node --test studio/test*js
lean studio/lean/Semantics.lean
lean studio/lean/Moves.lean
python studio/lean/check.py
CHROMIUM=/percorso/chromium LEAN=/percorso/lean python studio/check_browser.py
```

136 test Python e 16 Node superati. Chromium offline ha riprodotto 3.391 nodi dalla campagna estesa, 1.805 dalla campagna breve e il ripristino senza duplicati. Lean ha verificato quattro risultati generali, il caso Sierpiński, 66 certificati nella campagna breve e due lemmi del frammento semantico. Il controllo falso fallisce. La build confronta sorgenti, campagna, coordinate e impronte con le ricevute locali. Queste presuppongono una revisione attendibile del repository. Non costituiscono una firma crittografica. Il benchmark ricostruisce la tabella delle implicazioni fino a quattro punti prima dei controlli. T1 implica T2 su questi modelli, mentre nella topologia cofinita infinita l’implicazione fallisce.

### Registro delle evidenze e limiti

| Risultato | Evidenza | Limite |
|---|---|---|
| Scambio, polarità, restrizione e disgiunzione | Sette lemmi in studio/lean/Moves.lean, inclusa l’ostruzione su Empty, compilati con Lean 4.19 senza assiomi | Schemi generali. Nessun certificato automatico di corrispondenza tra singola mossa JS e lemma. |
| 450 previsioni direzionali sulle 29 formule guidate | studio/test_moves.js, tutte le mosse di primo livello con verso previsto, fino a tre punti | Test finito, senza garanzia di implicazione stretta. |
| M9 a due ipotesi | Controllo sintetico dei profili e della minimalità per inclusione sulla coppia | Nessun risultato universale o di originalità. |
| Confronto con il corpus | Prova in Chromium e controllo della coincidenza T1/discreto | I confronti sono calcolati a richiesta. Solo la ricerca dedicata viene salvata. |

MDA-Move/1 registra famiglia, percorso, termine precedente e successivo, polarità, effetto e motivazione per la prima derivazione di ogni nodo. Il contesto propaga i segni lungo il cammino. L’antecedente, il complemento e i due argomenti della disgiunzione insiemistica invertono il segno. Uguaglianza ed equivalenza logica lo rendono indeterminato. Il valore unknown lascia aperta la relazione. Le ulteriori derivazioni nel grafo conservano etichetta e percorso. I profili finiti non entrano nella chiave canonica.

### Priorità successive

1. Estendere Semantics.lean fino alla corrispondenza tra AST, maschere finite e topologia Mathlib. Richiedere casi negativi per ogni traduzione.
2. Confrontare BFS e ricerca a priorità a parità di budget. Misurare i discendenti persi con regole asimmetriche e reduction=canonical-v1.
3. Aggiungere checkpoint della coda a metà ricerca e provare su Android fisico. Chromium offline ha controllato le larghezze 412, 800 e 1024 px.
4. Integrare la revisione bibliografica con citazioni puntuali e dipendenze. I 70 documenti VeryMath sono consultabili offline. Gli strumenti esterni e i loro aggiornamenti non si avviano automaticamente.

# Consegna a Claude Code · 13 dicembre 2026

Lavora sul ramo codex/lean-statement-binding dopo aver controllato lo stato locale e preservato eventuali modifiche concorrenti. Leggi [architettura](ARCHITETTURA_MDA.md), [manuale](../studio/README.md) e il master del progetto. Il requisito principale è che Simone possa aprire un solo file HTML sul tablet, scegliere una definizione e lasciare evolvere la rete offline. Conserva la storia e le prove precedenti. Mantieni separati archivio editoriale, esperimenti e prove.

## Riproduzione dalla radice

```sh
python3 studio/build.py
python3 -m pytest -q
node --test studio/test_engine.js studio/test_network.js
python3 studio/lean/check.py --lean lean
python3 studio/check_browser.py
```

Il controllo browser richiede Playwright Python, Chromium e Lean disponibili localmente. CHROMIUM e LEAN consentono di indicare gli eseguibili. Per rigenerare le ricevute solo dopo revisione usa --save e ricostruisci l'HTML. Verifica che il database di origine sia rimasto invariato. Non sovrascrivere una copia di lavoro modificata.

## Ordine di lavoro

1. Collega l'AST tipato a una semantica Lean con teoremi di correttezza degli operatori. Inizia da appartenenza, singoletto e chiusura. Verifica la corrispondenza fra Space e Mathlib. Un test negativo deve fallire cambiando formula a parità di modello.
2. Introduci una libreria versionata di produzioni derivate. Estrai sottoalberi ricorrenti, astrai variabili rispettando i legami, verifica tipi, espansione inversa e costi. Prima di attivare una macro richiedi che riproduca i casi antecedenti e superi esempi tenuti fuori dalla selezione. Archivia origine e dipendenze, permetti disattivazione e ripristino. Mantieni limiti espliciti di profondità e lavoro.
3. Estendi le 28 radici prive di ricetta una alla volta. Ogni scheda deve indicare convenzioni, testo sorgente, formula, un modello positivo e un controllo negativo quando possibile. Esamina il ponte sospeso prima di correggerlo. Mantieni separata la revisione delle 17 congetture pregresse.
4. Aggiungi la ripresa della coda dopo chiusura della pagina, versionando i salvataggi e testando un arresto a metà campagna. Prevedi un pacchetto Android locale se i browser limitano file e Worker.
5. Separa campione di selezione e controllo. Misura copertura, duplicati, falsi positivi e costo prima di aumentare l'autonomia. Le fonti esterne restano facoltative e i riferimenti bibliografici richiedono revisione.

Accettazione minima sulla versione corrente in profilo pulito e senza rete. Avvio con 1.639 nodi, campagna di 19 ricerche fino a 1.805, 66 certificati controllabili, esportazione e doppio ripristino senza duplicati. Segnala esplicitamente le differenze se cambi il campione. Aggiorna registro, test, manuale e file autonomo nello stesso ciclo di consegna.
