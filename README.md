# MDA Studio · La rete delle variazioni

**Prima prova** · In **Inizia** premi **Cerca un controesempio**. Per una tua domanda scegli **Confronta due proprietà**. La rete completa resta nella scheda **Rete**.

Apri **Biblioteca** per esplorare 49 schede. In **Esplorazioni** puoi sospendere e riprendere la campagna. Leggi il [registro di sviluppo](MASTER-SPECIFICATION.md#19-registro-di-sviluppo--14-dicembre-2026).

[Stato verificato e roadmap](docs/CONSEGNA_RETE_CLAUDE.md) · [Materiali VeryMath](docs/VeryMath.md) · [Specifica](MASTER-SPECIFICATION.md)

Nel **Laboratorio** scegli «Formula una domanda senza codice», poi «Mostra formula». Puoi passare dai simboli all’italiano o al codice e modificare un termine con anteprima. In **Esplorazioni → Riproduci la campagna di riferimento** trovi anche le 92 ricerche del 13 dicembre. Da una copia pulita si arriva a 3.391 nodi.

**[Scarica MDA-Studio.html](https://github.com/ippopotamoscemo55-alt/MDA/blob/codex/lean-statement-binding/studio/MDA-Studio.html)** · [Manuale](https://github.com/ippopotamoscemo55-alt/MDA/blob/codex/lean-statement-binding/studio/README.md) · [Architettura](https://github.com/ippopotamoscemo55-alt/MDA/blob/codex/lean-statement-binding/docs/ARCHITETTURA_MDA.md) · [Consegna a Claude](https://github.com/ippopotamoscemo55-alt/MDA/blob/codex/lean-statement-binding/docs/CONSEGNA_RETE_CLAUDE.md)

1. Apri il link con il tuo account GitHub e scegli **Download raw file**. Apri il file scaricato nel browser. Puoi scollegarti. Tieni la scheda aperta durante i calcoli.
2. Esplora la mappa di 40 radici. Per un primo esperimento scegli **Esplorazioni → Riproduci la campagna di riferimento → Riproduci 19 ricerche**. La rete passa da 1.639 a 1.805 nodi in una copia pulita.
3. Per una domanda personale scegli una radice o scrivi una formula MDA/1. Esporta la rete in JSON prima di spostare il file o cancellare i dati del browser.

Le 15 radici con schede eseguibili sono il primo nucleo di topologia. Una verifica su modelli finiti non basta a dimostrare un enunciato universale. Solo la ricerca facoltativa su Crossref richiede la rete. Il codice si trova sul [ramo di sviluppo](https://github.com/ippopotamoscemo55-alt/MDA/tree/codex/lean-statement-binding/).


## Lab 02 · Variazioni di una definizione

[Scarica l’atlante HTML](docs/demo/MDA.html) e aprilo nel browser. In Variazioni scegli il vincolo «y ∉ U oppure x ∉ V». Sposta la scelta degli aperti prima del secondo punto. I prefissi xyUV, xUyV e xUVy permettono di confrontare T₀, T_D e T₁⁄₂. I 24 casi sono precalcolati in Python. Gli argomenti generali sono note da revisionare. [Consegna a Claude](docs/PASSAGGIO_CLAUDE.md).

## Laboratorio degli assiomi di separazione

Scarica [MDA.html](docs/demo/MDA.html) e aprilo in un browser con JavaScript. Funziona offline. Nella scheda Esperimento prova a togliere T₀ dalla regolarità più T₀ e osserva il controesempio all'implicazione verso T₂.

Per rigenerare l'atlante esegui `python3 -m mda lab --max-n 5` (predefinito 4, valori da 1 a 5). Il comando stampa il percorso HTML, produce il JSON e registra l'esecuzione nel database selezionato. Per usare una copia vedi [CLAUDE.md](CLAUDE.md). Le schede sono argomenti da revisionare. Per i limiti del controllo Lean leggi [LEAN_BINDING.md](docs/LEAN_BINDING.md).

Ambiente persistente per l'esplorazione matematica. Primo dominio: topologia generale.

MDA registra oggetti matematici, relazioni tipizzate e trasformazioni, genera in modo sistematico variazioni e congetture, cerca controesempi, verifica conseguenze logiche, prepara enunciati per Lean 4 e conserva la storia completa di ogni operazione. Ogni oggetto ed enunciato ha uno stato epistemico che può cambiare solo in presenza di un'evidenza adeguata (vedi `docs/CONVENTIONS.md`).

## Requisiti

Python 3.10 o successivo, SQLite (incluso in Python), NetworkX, SymPy. Nessun servizio a pagamento.

In Termux:

```
pkg install python git
pip install -r requirements.txt
```

Per i test: `pip install -r requirements-dev.txt`.

## Avvio

Un solo punto di ingresso, dalla cartella del progetto:

```
./mda.sh init        # migra il database (con backup) e carica la base di conoscenza
./mda.sh status      # riepilogo
./mda.sh cycle       # ciclo completo degli agenti: esplora, verifica, critica, formalizza
./mda.sh export      # crea exports/map.html, la mappa navigabile
```

In Termux la mappa si apre con `termux-open exports/map.html`. Funziona offline.

Equivalente senza script: `python3 -m mda <comando>`. Per usare un altro database: `./mda.sh --db percorso.db <comando>` oppure la variabile `MDA_DB`.

## Comandi principali

| Comando | Effetto |
|---|---|
| `objects`, `object ID\|slug` | elenco e scheda degli oggetti |
| `statements`, `statement ID -v` | elenco e scheda degli enunciati, con evidenze e controesempi |
| `add-object NOME --definition ...` | registra un oggetto (nasce "generato") |
| `relate A B TIPO` | relazione tipizzata (`relation-types` per l'elenco) |
| `add-statement TESTO --implication T2:T1` | registra un enunciato strutturato |
| `add-statement TESTO --preservation T2:quotient` | idem, per la preservazione di una proprietà |
| `verify [ID]` | conseguenza logica, poi ricerca di controesempi finiti |
| `evidence statement ID --kind literature --verdict supports --reference "..."` | evidenza manuale |
| `set-status statement ID STATO --note ...` | cambio di stato, rifiutato se non giustificato |
| `formalize object ID --definition ...` | formalizzazione (bozza) |
| `lean ID` / `lean ID --file prova.lean` | enunciato Lean 4 / verifica di una prova |
| `lit ID` | ricerca su arXiv (richiede rete) |
| `cycle --online` | ciclo completo con ricerca bibliografica |
| `history`, `doctor`, `backup` | cronologia, controlli di integrità, backup |
| `rete-import FILE... [--dry-run]` | valida e importa rientri JSON della rete delle variazioni |
| `export` | scrive `exports/map.html` e, se la rete è importata, `exports/rete.html` |
| `rete-html data/rete/rete-variazioni.html` | importa la rete completa (base e rientri) dall'HTML del Drive |
| `rete-base FILE` | importa la rete base (radici, mosse, bersagli) |
| `rete-list --radice SCOM --esito aperta`, `rete-show ID` | consultazione della rete |
| `rete-next-id SCOM-M1` | primo id libero (V ≥ 20) sotto un genitore |
| `rete-link`, `rete-links [ID] [--object N]`, `rete-link-review N [--remove]` | collegamenti fra rete e oggetti di MDA |
| `rete-stats`, `rete-export --autore claude` | statistiche, esportazione nel formato del MASTER |

## Rete delle variazioni

MDA conserva la rete del progetto "Automatic Mathematical Discovery" (cartella Drive, `MASTER MESSAGE.md`). Il validatore applica lo schema del MASTER §5-§6: campi obbligatori, id `RADICE-Mx-Vy` con V ≥ 20, mosse M1-M18, verdetti ed esiti a vocabolario chiuso, `ritorno` obbligatorio per l'esito omonimo, nessun nodo che nasce verificato, id duplicati scartati, e nessun agente che verifica i propri nodi. `--dry-run` controlla un rientro senza salvarlo.

## Test

```
python3 -m pytest -q
```

## Documenti

- `ARCHITECTURE.md`: moduli e modello dei dati.
- `docs/CONVENTIONS.md`: stati epistemici, convenzioni matematiche, limiti delle verifiche.
- `docs/STATE.md`: stato del progetto per chi riprende il lavoro.
- `docs/AUDIT.md`: audit del codice iniziale.
- `DECISIONS.md`, `ROADMAP.md`, `TODO.md`, `CHANGELOG.md`.
