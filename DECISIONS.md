# Decisioni

Ogni decisione ha un identificativo stabile. Le nuove vanno in coda.

## D-001 (2026-12-10) Sostituzione degli script `core/`

Gli script originali erano sei moduli indipendenti che creavano ciascuno le proprie tabelle, stampavano invece di restituire valori e usavano il percorso fisso `~/MDA/database/mda.db` (difetti 1-18 in `docs/AUDIT.md`). Correggerli uno per uno avrebbe richiesto di riscriverne ogni funzione e di centralizzare lo schema, cioè una riscrittura. Si è scelto un pacchetto nuovo, conservando:

- tutti i dati (tabelle `legacy_*`, migrazione riga per riga con provenienza, copia del database originale);
- la lista di stati di `review.py`, estesa e separata fra oggetti ed enunciati;
- la scheda di formalizzazione (definizione, ipotesi, proprietà da studiare, osservazioni);
- lo storico dei cambi di stato.

Il codice originale resta nella storia Git (commit `7d6e4e6`).

## D-002 (2026-12-10) Un solo pacchetto `mda/`

Le cartelle suggerite (`generators/`, `verification/`, `agents/`, ...) sono sottopacchetti di `mda/`. Cartelle di primo livello separate avrebbero richiesto di configurare `PYTHONPATH` o di installare il progetto. `transformations/` e `generators/` sono riuniti in `exploration/` e `topology/kb.py` finché non c'è un secondo dominio.

## D-003 (2026-12-10) Oggetti ed enunciati separati

Uno spazio non può essere una congettura. Gli oggetti hanno stati propri (`generated`, `formalized`, `known_in_literature`, `rejected`); le congetture sono enunciati. La variazione legacy "Spazio topologico quoziente" aveva stato `conjecture`: è migrata come oggetto `generated` e lo stato originale resta nello storico.

## D-004 (2026-12-10) Nessuna fusione automatica dei duplicati

La migrazione ha trovato che "Spazio topologico quoziente" (variazione) e "Spazio quoziente" (concetto) derivano dalla stessa trasformazione applicata allo stesso oggetto. È registrata una relazione `possible_duplicate_of`; la fusione spetta a un umano. Il duplicato "Quoziente test" della tabella `transformations` è stato assorbito nella stessa derivazione e registrato negli eventi.

## D-005 (2026-12-10) Spazi finiti come motore di controesempi

La verifica computazionale usa spazi topologici finiti, enumerati in modo esaustivo fino a 4 punti per impostazione predefinita (5 su richiesta, circa 4 secondi su un PC). Sono leggeri, esatti e producono controesempi controllabili a mano. Il loro limite (T1 = discreto, tutto compatto) è gestito dall'evidenza critica `inconclusive` e dal divieto di promuovere a `verified` sulla sola base di una ricerca finita.

## D-006 (2026-12-10) "Regolare" e "normale" senza T1

Si segue Mathlib e non Munkres, così gli enunciati Lean generati corrispondono alle definizioni usate nel calcolo. Con l'assioma T1 incluso, su spazi finiti regolare e normale coinciderebbero con discreto e la ricerca non direbbe nulla.

## D-007 (2026-12-10) Lean 4 opzionale e mai simulato

Lean con Mathlib richiede diversi GB e probabilmente non gira in Termux. MDA genera gli enunciati Lean e accetta una prova solo se il comando Lean configurato termina senza errori e senza `sorry`. Se Lean non è installato lo dichiara e non registra evidenze.

## D-008 (2026-12-10) Nessun modello linguistico collegato

Gli agenti sono deterministici. L'interfaccia `LLMProvider` è pronta, ma collegare un'API ha un costo: serve il consenso esplicito del proprietario, con un budget di circa 5 euro al mese.

## D-009 (2026-12-10) Mappa HTML senza librerie esterne

La mappa è un unico file HTML con layout a forze scritto a mano in SVG e JavaScript. Funziona offline sul tablet e non scarica nulla da CDN.

## D-010 (2026-12-10) Il database è versionato in Git

`database/mda.db` resta nel repository perché è la memoria del progetto ed è piccolo. I backup automatici sono esclusi da Git; la copia del database originale (`mda-legacy-initial-import.db`) è inclusa.

## D-011 (2026-12-10) La rete delle variazioni è la fonte di lavoro del progetto

La cartella Drive "Automatic Mathematical Discovery" contiene il metodo (MASTER MESSAGE), la rete (34 radici, mosse M1-M18, oltre 1000 nodi nella versione più recente secondo il proprietario) e i rientri di più agenti. MDA ne diventa l'archivio persistente: schema v3, validatore conforme al MASTER, importatore dei rientri. Il protocollo del MASTER (un nodo con errori non entra, l'id duplicato è scartato, nessuno verifica i propri nodi) è applicato dal codice e non solo dichiarato.

## D-012 (2026-12-10) Vocabolari separati per rete e motore epistemico

Gli esiti del MASTER (nota, elementare, riformulazione, aperta, errata, banale, ritorno, candidata, non-si-applica) e gli stati dei nodi (proposto, verificato, in letteratura, chiuso, sospeso) restano quelli del MASTER. Non vengono tradotti negli stati di `objects`/`statements`: "elementare + verificato" non coincide con `proved` (manca una prova formale), e una traduzione automatica farebbe perdere informazione. Il collegamento fra i due livelli sarà esplicito, nodo per nodo.

## D-013 (2026-12-10) Rete base nel repository

Gli HTML della rete (7 MB e 3,8 MB) sono scaricati dal Drive su disco e conservati in `data/rete/` (repository privato); l'importatore li legge da lì. Il file `rientri/claude-2026-12-05.json` del Drive è già contenuto nel blocco rientri dell'HTML e non va importato a parte.

## D-014 (2026-12-10) Importazione dall'HTML con le regole della pagina

`rete-html` ricostruisce la rete con le regole della pagina (`buildBase`, `normalize`, `checkNode`, `applyOp`): i difetti che la pagina tratta come avvisi (var < 20, autore mancante, campi extra) non scartano il nodo, così il database contiene gli stessi bersagli che la pagina mostra. In più si applica la regola del MASTER §10: le 22 operazioni in cui un autore verifica un proprio nodo sono respinte e quei nodi restano "proposto". I rientri nuovi consegnati come file restano soggetti al validatore stretto (`rete-import`). I chiusi della rete base diventano stato "chiuso" con una voce nello storico.

## D-015 (2026-12-10) Banco di prova come controesempi infiniti

Gli spazi del MASTER §9 il cui significato è univoco entrano in `mda/topology/bench.py` con le nove proprietà di MDA e un riferimento, più il piano di Sorgenfrey (regolare e non normale). Un'implicazione è confutata quando uno spazio del banco ha le premesse e non la conclusione; l'evidenza è di tipo "counterexample" con metodo "bench" e riferimento. Il critico usa lo stesso controllo sugli enunciati già accettati. Lo stesso vale per le preservazioni, con istanze concrete di costruzione (`bench.CONSTRUCTIONS`) di cui sono note le proprietà degli argomenti e del risultato. Le proprietà sono state inserite dall'agente di sviluppo e vanno controllate sul testo; i test verificano la coerenza interna e con i risultati noti.

## D-016 (2026-12-10) Casi particolari di costruzioni

Sottospazio aperto e sottospazio chiuso sono casi particolari di sottospazio. Se P si conserva per sottospazi, l'enunciato sul caso particolare è verificato (evidenza "entailment", metodo "specialization"); un controesempio per il caso particolare confuta l'enunciato generale.

## D-017 (2026-12-10) Collegamenti fra rete e MDA per parole chiave, da rivedere

La tabella `rete_links` (schema v4) collega i nodi della rete agli oggetti di MDA. Il collegatore automatico usa due regole: le radici che coincidono con una proprietà o costruzione di MDA, e i nodi il cui testo nomina uno spazio del banco di prova (per esito "errata": controesempio citato). È una ricerca per parole chiave: dice che il nodo nomina lo spazio, non che il nodo ne usa la stessa definizione (per esempio "cofinita" vale per insiemi qualsiasi, l'oggetto di MDA è su ℕ). Ogni collegamento automatico nasce con reviewed = 0; `rete-link-review` lo conferma o lo rimuove.

## D-018 (2026-12-13) Separare l'esperimento dalla certificazione

Il laboratorio conserva i risultati in JSON e una traccia in runs. Non modifica statements. Un testimone finito, una scheda di catalogo e una catena di regole hanno provenienze distinte. L'adattatore Lean permette la promozione automatica solo sul modello canonico e per tattiche ristrette, in ambiente attendibile. Vedi docs/LEAN_BINDING.md.

## D-019 (2026-12-13) Profili finiti e identificazioni teoriche

La grammatica conserva gli ordini x prima di y e U prima di V. Una variazione anticipa un esistenziale o rafforza la condizione interna. I profili finiti non identificano proprietà generali. Il testo di interpretation e gli archi di CHAIN sono aggiunti manualmente e non hanno autorità di certificazione. Gli esempi e le regole introdotti per il laboratorio restano separati dal banco usato dagli agenti.
