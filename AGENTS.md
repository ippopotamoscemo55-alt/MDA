# MDA · indicazioni per il lavoro nel repository

Lo scopo è esplorare variazioni di definizioni matematiche, verificarne le conseguenze e conservare la provenienza di ogni passaggio. Per lo stato del lavoro leggere le ultime sezioni pertinenti di MASTER-SPECIFICATION.md e aggiornarle a ogni tappa, indicando risultati, limiti e controlli riproducibili.

- Iniziare da git status, dal diff e dalle funzioni coinvolte. Evitare scansioni integrali, output di file generati e riepiloghi ripetuti. Per un errore, individuare la causa prima di ripetere il test.
- Distinguere test su campioni, controesempi controllati, prove generali e precedenti bibliografici. Un profilo finito non certifica equivalenza. Una ricerca senza risultati non dimostra novità.
- Per Studio modificare i sorgenti in studio/ e rigenerare con python studio/build.py. Il file HTML deve restare utilizzabile offline. Non eseguire sorgenti Lean provenienti dal client.
- Scegliere i test per il livello modificato. Per le prove usare studio/lean/verify_all.py, per il servizio studio/check_local_lean.py e per l’interfaccia studio/check_browser.py. LEAN e CHROMIUM indicano gli eseguibili locali.
- Prima della pubblicazione verificare il ramo di destinazione e le modifiche concorrenti. Il codice di Studio in sviluppo si trova su codex/lean-statement-binding. Non sovrascrivere modifiche altrui.

## Consegna condivisa con Claude

Per lo stato corrente leggere la sezione iniziale di docs/STUDIO_CLAUDE.md sul ramo di sviluppo e le ultime sezioni pertinenti di MASTER-SPECIFICATION.md. A ogni modifica di obiettivi, interfacce, risultati formali, blocchi o procedure aggiornare entrambi nella stessa tappa. Registrare quali controlli sono stati eseguiti e quale ipotesi resta aperta. Allineare CLAUDE.md se cambia il percorso di ripresa. Per gli esperimenti applicare le procedure pertinenti di docs/VeryMath.md. Quando si lavora da master, consultare i sorgenti sul ramo codex/lean-statement-binding.
