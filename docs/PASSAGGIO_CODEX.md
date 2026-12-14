# Passaggio a Codex · 14 dicembre 2026

Ramo `claude/lab-revisione`, derivato da `codex/lean-statement-binding` (cfadbbb). Lo stato tecnico è nelle sezioni 32–35 di [MASTER-SPECIFICATION.md](../MASTER-SPECIFICATION.md) e in [STUDIO_CLAUDE.md](STUDIO_CLAUDE.md).

## Compilato davvero

Tutto con il binario ufficiale di Lean 4.19.0, senza Mathlib, tramite `python3 studio/lean/verify_all.py`:
- Mutable.lean (ambiente mutabile di `decide`);
- Validate.lean (`validate` ⇒ `Formula.ok`);
- Tables.lean (tabelle di `model(m)` ⇒ `Core.run`; i 186 spazi verificati con `decide`);
- Bits.lean (operazioni a 32 bit negli intervalli usati);
- Parse.lean e Lex.lean (`print` iniettiva, `parse` inverte `print`);
- Visits.lean (budget composto, fino a `Core.run`).

Assiomi: propext e Quot.sound. Nessun `sorry`.

Con Mathlib v4.19.0 su GitHub Actions (run 49241898231):
- #32, #45, #46, #47, #49 e #50 compilano con `infer_instance`;
- #39 compila con una prova manuale da rivedere;
- #25, #29, #36, #41 e #48 restano aperte;
- nessuno stato è stato promosso.

## Recuperato dalla sessione precedente

Il ramo `claude/lean-ci-pendente` conserva prove Lean e `lean_ci.py` della sessione Claude del 10 dicembre. Non sono mai state compilate e usano Mathlib v4.36.0. Il nuovo `mda/verification/lean_ci.py` su questo ramo le sostituisce e non scrive nel database.

## Dubbi

- `check`, `execTB`, il parser e `lex` sono traduzioni manuali del codice JavaScript. I test `*_conformance.js` le confrontano con il motore senza dimostrarle.
- Una prova manuale come quella di #39 supera `#print axioms` ma esce dal sottoinsieme di `verify_proof`. La promozione richiede una decisione di Simone.
- Non ho classificato in modo indipendente le 24 formule di variations.py né rivisto i 40 casi indecisi del laboratorio.
