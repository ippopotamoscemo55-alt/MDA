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
