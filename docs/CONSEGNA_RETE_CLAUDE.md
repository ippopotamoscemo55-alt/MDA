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
