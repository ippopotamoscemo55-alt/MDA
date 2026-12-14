# Ripresa condivisa di MDA

Prima di riprendere, leggi [AGENTS.md](AGENTS.md), la [consegna operativa](https://github.com/ippopotamoscemo55-alt/MDA/blob/codex/lean-statement-binding/docs/STUDIO_CLAUDE.md) e le ultime sezioni di [MASTER-SPECIFICATION.md](MASTER-SPECIFICATION.md). Verifica il ramo e i cambiamenti successivi alla consegna. L’obiettivo prioritario è collegare la semantica matematica generale all’esecuzione di MDA. Le indicazioni storiche seguenti si applicano ai rispettivi laboratori.

Quando cambia lo stato tecnico, aggiorna la consegna condivisa e la specifica con risultati, limiti, comandi effettivamente provati e primo problema aperto. Conserva le modifiche locali degli altri collaboratori.

## Storico · Lab 02

Inizia da [docs/PASSAGGIO_CLAUDE.md](docs/PASSAGGIO_CLAUDE.md). La procedura Git e SQLite qui sotto rimane valida. Per i risultati aggiornati usa docs/STATE.md. Il riepilogo Lab 01 è conservato per confronto.

Simone vuole sviluppare un laboratorio di esplorazione matematica riproducibile, utilizzabile da Android. Il ramo di integrazione è `codex/lean-statement-binding`, derivato da `claude/fase-a-stabilizzazione` al commit `62c6e6f`. Il lavoro di Codex è su GitHub. I file non pubblicati nella sessione Claude potrebbero essere presenti soltanto nel suo ambiente. Non sono stati recuperati qui.

## Ripresa sicura

1. Controlla prima `git status --short --branch`, i file non tracciati, il diff e gli ultimi commit. Conserva separatamente le modifiche Lean pendenti, incluso l'eventuale lean_ci.py. Evita reset, pulizia e sovrascritture. Non includere credenziali o database di prova nei commit.
2. Esegui `git fetch origin codex/lean-statement-binding`. Per tenere separata la sessione precedente puoi usare un nuovo worktree libero con `git worktree add -b claude/lab-revisione ../mda-revisione origin/codex/lean-statement-binding`. Lavora lì, recuperando selettivamente le prove salvate. Non sostituire in blocco mda/verification/lean.py.
3. Leggi docs/STATE.md, docs/LEAN_BINDING.md e DECISIONS.md. Installa le dipendenze di sviluppo nell'ambiente Python del progetto. Esegui la suite completa e confronta i risultati. Nel Lab 01 il checkout parziale di Codex ha eseguito 107 test, con cinque sottocasi e un avviso di deprecazione di anyio. La precedente esecuzione di Claude riferiva 112 test prima delle modifiche. I due insiemi non coincidono.
4. Per riprodurre il laboratorio senza scrivere nel database attivo usa una copia SQLite. Dalla radice del nuovo worktree esegui in una shell POSIX:

```sh
set -e
python3 -m pytest -q
labdir=$(mktemp -d)
export MDA_DB="$labdir/lab.db"
python3 - <<'PY'
import os, sqlite3
src = sqlite3.connect("file:database/mda.db?mode=ro", uri=True)
dst = sqlite3.connect(os.environ["MDA_DB"])
src.backup(dst)
assert dst.execute("PRAGMA integrity_check").fetchone()[0] == "ok"
dst.close()
src.close()
PY
python3 -m mda lab --max-n 5 --out "$labdir/report"
python3 -m mda doctor
```

## Risultato storico del Lab 01 al commit 93e7a0c

Il file docs/demo/MDA.html è autonomo. La matrice ha 110 direzioni fra 11 proprietà. Dei 186 spazi fino a cinque punti a meno di omeomorfismo, uno è vuoto. Si ottengono 43 controesempi finiti, 35 casi con esempi di catalogo ma senza testimone finito nel campione, 32 deduzioni. Il file docs/demo/lab.json ha SHA-256 bdcd0b3f9a574152c65d776956afafa61933304ed82be99581c19286efb8ef38. Il confronto esatto presuppone lo stesso database e la stessa versione del codice. Le convenzioni sono Reg e Nor senza T1, T3 = Reg + T1, T4 = Nor + T1. R0 e R1 nel JSON sono chiavi interne delle congiunzioni Reg + T0 e Reg + T1, non gli assiomi classici R₀ e R₁.

La scheda Esperimento ricalcola congiunzioni sulle sette proprietà di base tramite profili minimi e chiusura per regole. Il catalogo è manuale. Un esito indeciso non prova l'indipendenza. Il comando lab registra solo la sessione e il riepilogo, senza promuovere gli enunciati.

## Prossimo lavoro scientifico

- Rivedi le 17 schede in mda/exploration/preservation_notes.py, abbinate per forma e non per numero. Mantieni il loro stato di congetture fino a verifica. Inizia da #45 (sottospazi discreti), poi #46 e #47 per specializzazione. Per #39 controlla la normalità senza T1. La classe indiscreta non è ancora supportata dal generatore Lean.
- Recupera eventuali prove Lean dalla tua sessione. Fissa le versioni di Lean e Mathlib. Verifica prima T2 ⇒ T1 con un compilatore reale e un caso negativo. Controlla il tipo e gli assiomi usati. Il verificatore attuale limita le tattiche automatiche, la sola compilazione di un file arbitrario non identifica la proposizione provata. Registra le versioni e conserva i log. Nessun servizio a pagamento o addebito senza consenso.
- Confronta la matrice con l'esperimento interattivo. Valuta nuovi casi soltanto dopo aver controllato le fonti delle schede del catalogo. Non confondere assenza di controesempi, deduzione, prova formale e novità bibliografica.
- Il controllo doctor sulla copia ha segnalato un possibile duplicato #2/#3, un ponte pendente, 568 associazioni da rivedere e 37 formalizzazioni in bozza. Evita correzioni automatiche distruttive.

Alla fine aggiorna il documento di stato, i test eseguiti e il riferimento all'ultimo commit. Conserva separati gli esiti delle verifiche reali e di quelle simulate.
