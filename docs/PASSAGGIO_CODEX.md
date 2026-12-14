# Passaggio a Codex · 14 dicembre 2026, sera

Ramo `claude/lab-revisione`, derivato da `codex/lean-statement-binding` (cfadbbb). Lo stato tecnico è nelle sezioni 32–39 di [MASTER-SPECIFICATION.md](../MASTER-SPECIFICATION.md) e in [STUDIO_CLAUDE.md](STUDIO_CLAUDE.md). Leggi per prime le sezioni 38 e 39.

## Fatto in questa sessione

L'obiettivo era togliere le traduzioni manuali fra engine.js e Lean (P0.4). Le funzioni del motore ora si traducono in modo automatico.

- **JsLib.lean**: semantica in Lean di un sottoinsieme chiuso di JavaScript. Comprende valori, `===`, `typeof`, operatori a 32 bit, `Map` dell'ambiente e `Map` come valore, oggetti costanti, `ToPropertyKey`, stringhe, `slice`/`map`/`join`, celle `let` incrementate con `++`, espressioni regolari senza flag e parametri predefiniti.
- **extract.js**: legge engine.js con acorn 8.19.2 e genera Lean. Due preset: `decide` produce DecideJs.lean, `validate` (con `MDA_EXTRACT=validate`) produce ValidateJs.lean. Un costrutto fuori dal sottoinsieme interrompe la traduzione. `verify_all.py` rigenera i due file e si ferma se differiscono da quelli nel repository.
- **JsRun.lean**: regole di esecuzione simbolica valide per ogni programma generato. Le regole hanno prove non definizionali (`Eq.trans rfl rfl`); con `rfl` il kernel andava in timeout.
- **DecideLink.lean**: `decide_correct` dimostra che ogni valore restituito da `decide` estratto è `Formula.run` sullo spazio. `decide_limit` dimostra che l'unico errore possibile è LIMIT. Nessuna ipotesi aperta oltre a quelle della sezione 38.
- **ValidateLink.lean**: `validate_sound` dimostra che, se `validate(t)` estratto termina, `Validate.check` accetta l'albero e il valore restituito è `t`. Vale sotto l'ipotesi esplicita `QuantStep`, cioè il caso `all`/`ex`, non ancora dimostrato. Foglie, operatori sconosciuti e i 20 operatori sono dimostrati.
- **validatejs_conformance.js**: accordo esatto fra `engine.validate` e ValidateJs su 1563 alberi, limiti compresi. È un confronto `#eval`, non una prova.

Scoperta: `engine.validate` accetta `[["not"], …]`, perché un array usato come chiave viene convertito in stringa. Validate.lean dichiarava il contrario. `parse` non genera questi alberi; da controllare grammatiche e mosse.

## Compilato davvero

Binario ufficiale di Lean 4.19.0, senza Mathlib, con `python3 studio/lean/verify_all.py` (acorn indicato dalla variabile `ACORN`, oppure installato con npm come nel job `studio`). Assiomi di DecideLink e ValidateLink: propext, Classical.choice e Quot.sound. Nessun `sorry`. pytest: 143 test superati. Node: 29 test superati.

Con Mathlib su GitHub Actions (run 49247140569) compilano le 12 congetture supportate. Nessuno stato è stato promosso: `lean-import --apply` attende il consenso di Simone.

## Cosa resta

1. Dimostrare `QuantStep` in ValidateLink.lean. Consiglio: un lemma per ciascuna forma degli argomenti, applicando l'ipotesi induttiva subito dopo la chiamata ricorsiva. La sezione 39 spiega perché `inv1` da sola si blocca.
2. Estrarre `parse`: le espressioni regolari e `match` con flag `g` sono già in JsLib e provate con `#eval`. Manca `notation` (Map con funzioni come valori).
3. Restano manuali e solo confrontati: `execTB` nel ruolo di specifica di `decide`, che è corretto perché dimostrato contro `Core.run`, e `lex`.
4. Restano aperte le decisioni di Simone: duplicato #2/#3, 568 associazioni, bibliografia, budget LLM e promozione delle prove.
