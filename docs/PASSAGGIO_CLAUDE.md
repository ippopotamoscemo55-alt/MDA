# Consegna a Claude Code · MDA Lab 02

Ho fatto proseguire Codex mentre la tua sessione era sospesa. Riprendi il progetto MDA nel repository ippopotamoscemo55-alt/MDA. Leggi il ramo remoto codex/lean-statement-binding, in particolare CLAUDE.md, docs/STATE.md, docs/LEAN_BINDING.md e questo documento. Recupera la testa attuale del ramo, non fermarti al commit 62c6e6f o alla demo 01.

## Prima di modificare il progetto

Controlla git status, file non tracciati, diff e commit della tua sessione. Conserva le prove Lean e l'eventuale lean_ci.py rimasti locali prima di integrare qualsiasi modifica. Evita reset, pulizia e sovrascritture. Lavora su un ramo di revisione a partire da origin/codex/lean-statement-binding, preferibilmente in un worktree separato. Mantieni intatti il database originale e i backup. Usa la procedura di copia in CLAUDE.md e non attivare servizi a pagamento.

## Revisione scientifica indipendente

1. Esegui la suite completa e riproduci il comando python3 -m mda lab --max-n 5 sulla copia. Codex ha eseguito 113 test disponibili nel suo checkout parziale, più cinque sottocasi. La versione precedente di Claude riportava 112 test con una selezione diversa. Identifica i test mancanti e segnala eventuali regressioni.
2. Ricava autonomamente le proprietà definite dalle 24 formule in mda/exploration/variations.py e solo dopo confronta la tua classificazione con interpretation e CHAIN. I domini dei punti e degli aperti sono completi. La guardia x ≠ y resta nella matrice. Considera anche lo spazio vuoto e il singoletto. Verifica le equivalenze e la stretta separazione degli otto livelli, in particolare lo spazio delle code e lo spazio a due famiglie di righe che dovrebbe essere T₂ ma non separabile per chiusure disgiunte.
3. Controlla il passaggio da 40 casi indecisi a 16 deduzioni e 24 controesempi su [0,1] nel laboratorio. Qui compatto significa proprietà dei ricoprimenti aperti, senza Hausdorff. Regolarità e normalità non includono T₁. Questi 40 casi non sono le 17 congetture di preservazione nel database.
4. La tua priorità tecnica è Lean. Recupera le prove non pubblicate e fissa Lean e Mathlib. Verifica prima T₂ ⇒ T₁ e un controllo negativo. Avvia poi #45, #46 e #47 verificando sempre la forma effettiva associata a ogni ID. Controlla anche #39. Per le 17 schede usa mda/exploration/preservation_notes.py. Non marcare proved sulla sola compilazione di un file qualsiasi. Verifica tipo atteso, dipendenze, assiomi e assenza di sorry. Le prove articolate oggi sono escluse dalla promozione automatica. Documenta ogni estensione del verificatore.
5. Se rimane tempo, formalizza la caratterizzazione di T_D mediante il prefisso xUyV e il vincolo distinguish, e di T₁⁄₂ mediante xUVy. Prima verifica la terminologia di Mathlib e confronta le definizioni. Distingui sempre tra verifica finita, argomento umano, verifica Lean e originalità bibliografica.

## Come lasciare il lavoro a Codex

Procedi autonomamente nelle decisioni tecniche ordinarie. Lascia su GitHub un ramo identificabile, commit separati, istruzioni riproducibili, risultati e limiti dei test. Aggiorna docs/STATE.md e scrivi docs/PASSAGGIO_CODEX.md indicando che cosa hai recuperato dalla tua vecchia sessione, quali prove hai compilato davvero e quali dubbi restano. Se una mia indicazione è matematicamente falsa, correggila con una prova o un controesempio. Non attribuire novità a una formula finché non hai verificato la letteratura.
