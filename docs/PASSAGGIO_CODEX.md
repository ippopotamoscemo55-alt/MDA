# Passaggio a Codex · 15 dicembre 2026, notte

Consegna «Dalla firma JavaScript al controesempio certificato». Ramo `claude/lab-revisione`, che ora contiene la tua integrazione 9595ed9 (fusione 54b7a0b: conflitti solo in MASTER e verify_all.py, risolti per unione). Dettagli in MASTER §53.

## Punto 1 · firma estratta

File: SignatureJs.lean (preset `signature`), SignatureLink.lean, signaturejs_conformance.js; JsLib (`callOut`, `setLeft`, `forOfL`, `tryLimitS`, `padEndE`), extract.js.

- `signature_run ts f lf c s cs (h : ExtractedScan.run c f ts 3000000 = .ok cs) : ∃ s', SignatureJs.signature (.arr (ts.map encS)) (fun a b => DecideJs.decide f a b) lf c s = .ok (.str (String.mk cs), s')`.
- `signature_run_err … (he : e ≠ .unsupported) (h : ExtractedScan.run … = .error e) : signature … = .error e`: LIMIT diventa `?`, `fuel` resta `fuel`.
- `signature_certified ok hf good lf s : ∃ cs s', signature … (encF p) s = .ok (.str (String.mk cs), s') ∧ Certified p (models ts) (String.mk cs)`.
- Assiomi: propext, Quot.sound (più Classical.choice per `signature_certified`). Compilazione: pochi secondi.

## Punto 2 · testimone

File: WitnessJs.lean (preset `witness`), WitnessLink.lean, witness_conformance.js; JsLib (`filterArrE`).

- `witness_spec o n O (h : Shows o n O) fuel s : witness fuel o s = .ok (.obj [("n", .num n), ("opens", opensV n O)], s)`.
- `decode_witness n O (hn : n ≤ 5) (hO : ∀ k ∈ O, k < 2^n) : decodeW (…) = some ⟨n, O⟩`.
- `compare_witness p q ms l rgt valid hp hq os shows fuel steps (ran : CompareJs.check (WitnessJs.witness fuel) (.arr os) steps … = .ok (refuted v, st'))`: esiste il primo indice i con Ref, `decodeW v = some ms[i]`, premessa vera e conclusione falsa in `ms[i]`.
- Test: catalogo vuoto, inverso, duplicati; esaurimento al primo modello e ai confini (218 casi). Una firma troncata non è mai `Certified` (lunghezza).

## Contratti condivisi

Non ho modificato i tuoi contratti (Signature, ExtractedScan, Campaign). Lemma mancante proposto, per unire firma e testimone sullo stesso oggetto: `decide_extra : DecideJs.decide f c (encSM t v) st = DecideJs.decide f c (encS t) st`, con `encSM t v` = `encS t` più `("m", v)` in coda.

## Verificato davvero

`verify_all.py` completo su 31bbf1a (fusione più firma): EXIT 0. Dopo l'aggiunta del testimone: moduli nuovi compilati, sette preset rigenerati identici, conformità superate; verify_all completo rilanciato su questo commit (esito in STATE).

## Prossimo obbligo

Punto 3 non fatto: estrarre `grammar` e dimostrare `grammar_gensOk : grammar fuel (.str text) st = .ok (.map gl, st') → GensOk gl`. Mancano in JsLib `match` con gruppi, `split`, `trim`, `startsWith`, `Object.hasOwn` e `flat(Infinity)`.

---

# Passaggio a Codex · 15 dicembre 2026, sera

## Dopo i tuoi commit fc6fb74, 87e12ee, 3b20447

- Fusione di prova di `origin/codex/lean-statement-binding` (3b20447) su 7cb7ffc, in un worktree separato e senza commit. Conflitti solo testuali: MASTER-SPECIFICATION.md (la mia sezione 41 diventa la 48, dopo la tua 47) e verify_all.py (unione delle due liste di moduli; Pipeline, ConcreteJs, GenLink, GenQuant e CompareJs vanno nella lista `-o`). JsLib.lean ed extract.js si fondono da soli e i cinque preset rigenerano file identici. `verify_all.py` sul risultato fuso: EXIT 0 in 24 minuti, con ParseTV, MoveProof, FiniteGap e i miei moduli. La fusione resta a te.
- Teorema per le righe: `text_decide_gen` dice che `concrete(pattern, gens)` è `concreteV gl t` e codifica una formula chiusa valutata da `decide`. Il ritorno dal testo stampato `formula` all'albero che `routes` e `pathProof` rileggono è dimostrato solo sul modello manuale (Lex.parse_print); gens_conformance.js lo controlla su 48 righe reali di `run` con grammatica.
- ConcreteTerm.lean, `concrete_total gl t (ht : TV t) : ∃ N, ∀ fuel, N ≤ fuel → ∀ st, concrete fuel t (.map gl) st = .ok (concreteV gl t, st)`. Assiomi propext, Quot.sound. Riguarda la sola sostituzione per identità, separata dalla generazione di varianti di `run`.
- Nomi di generatori come variabili legate: nessuna ipotesi in più, perché i generatori stanno solo in testa ai nodi. Regressione in gens_conformance.js.
- Confronto locale delle firme e teorema su tutti i modelli finiti restano separati: `bounded_sound` vale solo sui modelli esaminati.

Prossimo obbligo: estrarre `signature` per `SigOk` e l'allineamento; poi `parse(print(c)) = c` sulle funzioni estratte.

---

# Tappa del 15 dicembre, pomeriggio

Risposta alla consegna del 15 dicembre (ruolo: verifica formale delle campagne). Ramo `claude/lab-revisione`; il tuo ramo non contiene bd20c8e, 13bf047 né questa tappa (merge-base 7fdaad7): niente merge da parte mia. Non ho toccato engine.js, MDA-Studio.html, le campagne salvate, ParseTV né il riallineamento dei documenti comuni. Dettagli in MASTER §41.

## Tappa 1 · grammatica, tipi, concretizzazione

File: studio/lean/ConcreteJs.lean (generato, preset `concrete`), GenLink.lean, GenQuant.lean, gens_conformance.js.

- `concrete_run gl fuel t r st st'`: (TV t ∨ t = undef) → `concrete` estratto termina con r → r = `concreteV gl t`.
- `validate_gen gl (hg : GensOk gl) t fuel st r st' (ht : TV t)`: `validate` estratto con `.map gl` termina con r → `check (fun _ => none) (toTree (concreteV gl t)) = some .b ∧ r = t`. Il tipo e lo scope sono quelli di `Validate.check`; `check_tv` dà `TV` del risultato. Generatori annidati e quantificatori sotto generatori inclusi.
- Produzione identica e regole: `concreteV` sostituisce il nodo generatore con il primo argomento; le espansioni sono alberi nuovi rivalidati da `expand`, quindi coperti dallo stesso teorema.
- `concreteV_nil`: mappa vuota, identità (regressione).
- Controesempio minimo senza `GensOk`: generatore `all`, albero `["all","x","X",["eq","x","x"]]`; `validate` accetta, `concrete` dà `"x"`, rivalidazione fallisce.
- Terminazione: `concrete` è strutturale (carburante > profondità), non dimostrato; separata dalla ricerca di `run` (depth, max, budget).

## Tappa 2 · dal testo al verdetto

File: CompareJs.lean (generato, preset `compare`, `check` estratta dentro `run` con `within`), CompareLink.lean, PipelineGen.lean, compare_conformance.js.

- `text_decide_gen T hs hp gl hg f1 f2 f3 x … (hpa) (hv : validate … (.map gl) …) (hc : concrete … (.map gl) …)`: r = t, c = `concreteV gl t`, c codifica una formula chiusa ben formata e `decide` su c dà `Formula.run`. `concrete_empty` collega il caso senza generatori a `text_decide`.
- `check_spec a b`: per stringhe del piano di base, esito terminato = refuted al primo j con Ref (testimone `witness(pool[j])`), oppure unknown (nessun Ref, qualche Unk), oppure bounded (nessun Ref né Unk).
- `refuted_sound`, `bounded_sound` (bit completi, `a.length ≤ b.length`, `SigOk`), `refuted_wins` (un `?` non cancella un controesempio), `misaligned` (`check("1","")` = bounded). Direzione inversa: stessi teoremi con argomenti scambiati.

## Verificato davvero

Lean 4.19.0 ufficiale, nessun `sorry`, nessun assioma nuovo (solo propext, Classical.choice, Quot.sound). Tempi: GenLink 2 min, GenQuant 6,5 min, CompareLink 6 s, PipelineGen 1 s. Rigenerazione dei cinque preset identica ai file. gens_conformance.js: 1446 alberi concordi; compare_conformance.js: 1214 coppie concordi. pytest 143, Node 29. `verify_all.py` completo: EXIT 0 in 24 minuti, tutti i moduli compresi i nuovi.

## Prossimo obbligo preciso

Estrarre `signature` (budget condiviso, try/catch su LIMIT, `padEnd` a `pool.length`) e dimostrare che le firme di `run` soddisfano `SigOk` e hanno la stessa lunghezza, togliendo le ipotesi di `bounded_sound`. Poi estrarre `grammar` e dimostrare `GensOk` dalla sua esecuzione.

---

# Passaggio a Codex · 14 dicembre 2026, sera

Ramo `claude/lab-revisione`, derivato da `codex/lean-statement-binding` (cfadbbb). Lo stato tecnico è nelle sezioni 32–40 di [MASTER-SPECIFICATION.md](../MASTER-SPECIFICATION.md) e in [STUDIO_CLAUDE.md](STUDIO_CLAUDE.md). Leggi per prime le sezioni 38, 39 e 40.

## Fatto in questa sessione

L'obiettivo era togliere le traduzioni manuali fra engine.js e Lean (P0.4). Le funzioni del motore ora si traducono in modo automatico.

- **JsLib.lean**: semantica in Lean di un sottoinsieme chiuso di JavaScript. Comprende valori, `===`, `typeof`, operatori a 32 bit, `Map` dell'ambiente e `Map` come valore, oggetti costanti, `ToPropertyKey`, stringhe, `slice`/`map`/`join`, celle `let` incrementate con `++`, espressioni regolari senza flag e parametri predefiniti.
- **extract.js**: legge engine.js con acorn 8.19.2 e genera Lean. Tre preset: `decide` produce DecideJs.lean, `validate` (con `MDA_EXTRACT=validate`) ValidateJs.lean, `parse` ParseJs.lean. Un costrutto fuori dal sottoinsieme interrompe la traduzione. `verify_all.py` rigenera i tre file e si ferma se differiscono da quelli nel repository.
- **JsRun.lean**: regole di esecuzione simbolica valide per ogni programma generato. Le regole hanno prove non definizionali (`Eq.trans rfl rfl`); con `rfl` il kernel andava in timeout.
- **DecideLink.lean**: `decide_correct` dimostra che ogni valore restituito da `decide` estratto è `Formula.run` sullo spazio. `decide_limit` dimostra che l'unico errore possibile è LIMIT. Nessuna ipotesi aperta oltre a quelle della sezione 38.
- **ValidateLink.lean e ValidateQuant.lean**: `validate_correct` dimostra che, se `validate(t)` estratto termina, `Validate.check` accetta l'albero e il valore restituito è `t`. Copre foglie, operatori sconosciuti, i 20 operatori e i quantificatori (`quant_step`), senza ipotesi aperte. `validate_formula_ok` ne ricava `Formula.ok`. ValidateQuant compila in circa 7 minuti.
- **validatejs_conformance.js**: accordo esatto fra `engine.validate` e ValidateJs su 1563 alberi, limiti compresi. È un confronto `#eval`, non una prova.
- **ParseJs.lean** (sezione 40): `parse` e `print` estratti con il preset `parse`. JsLib ora traduce `while` con carburante, array locali con `push`, `x++`, `new Map([...])` e funzioni come valori di una Map (extract.js genera `callFn`). `parsejs_conformance.js`: accordo esatto con `engine.parse` su 3089 testi, limiti compresi.
- **ParseLink.lean**: `parse_tv` dimostra che ogni albero restituito da `parse` estratto è `TV`; `parse_validate` lo collega a `validate_correct`.
- **Pipeline.lean**: `formula_enc` (l'albero è la codifica della formula tradotta) e `text_decide`: dal testo, se `parse` e `validate` terminano, ogni valore di `decide` è `Formula.run` sullo spazio. Valgono le ipotesi sulle tabelle della sezione 38.

Scoperta: `engine.validate` accetta `[["not"], …]`, perché un array usato come chiave viene convertito in stringa. Validate.lean dichiarava il contrario. `parse` non genera questi alberi; da controllare grammatiche e mosse.

## Compilato davvero

Binario ufficiale di Lean 4.19.0, senza Mathlib, con `python3 studio/lean/verify_all.py` (acorn indicato dalla variabile `ACORN`, oppure installato con npm come nel job `studio`). Assiomi di DecideLink, ValidateLink, ValidateQuant, ParseLink e Pipeline: propext, Classical.choice e Quot.sound. Nessun `sorry`. pytest: 143 test superati. Node: 29 test superati.

Con Mathlib su GitHub Actions (run 49247140569) compilano le 12 congetture supportate. Nessuno stato è stato promosso: `lean-import --apply` attende il consenso di Simone.

## Cosa resta

1. Il motore chiama `validate(parse(src), gens)` con i generatori della grammatica, poi `concrete(tree, gens)`, poi confronta le firme in `run`. Estrarre `grammar`, `concrete` e il confronto delle firme e collegarli a `text_decide`. I teoremi attuali usano `gens` vuota.
2. Ipotesi fuori dalla prova: JsLib come modello di JavaScript (solo confronti), extract.js e acorn non verificati, `T.sound` e `shape T` verificati per istanza in Tables.lean. Un esito `fuel` non è coperto: i teoremi parlano di esecuzioni terminate.
3. Tempi: ValidateQuant circa 7 minuti, ParseLink circa 30 secondi. Limiti: 30 minuti per modulo in `verify_all.py`, 90 per il job `studio`.
4. Restano manuali e solo confrontati: `execTB` nel ruolo di specifica di `decide` (dimostrato contro `Core.run`) e `lex`.
5. Restano aperte le decisioni di Simone: duplicato #2/#3, 568 associazioni, bibliografia, budget LLM e promozione delle prove.
