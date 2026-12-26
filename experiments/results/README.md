# Campagne di riferimento

Per consultare un rapporto aprire il file index.html della relativa cartella nel browser. Tutti i rapporti sono autonomi e funzionano offline. Gli archivi includono i dati e i sorgenti Lean collegati ai risultati.

| Cartella | Contenuto |
|---|---|
| laboratorio | 139 prove e 85 confutazioni |
| proiezioni | 58 equivalenze, 2 limiti espressivi e 220 controesempi ausiliari |
| fondamenti | 2 limiti riesaminati, 2 riduzioni, 4 equivalenze e 30 confronti |

Le campagne condividono alcuni enunciati. I conteggi non misurano il numero di scoperte originali. Per il quadro complessivo leggere [i tredici passaggi](../../docs/MDA-Passaggi.md).

## Avvio dal terminale di VS Code

Dalla radice del progetto, con Node.js e Lean 4.19.0 disponibili, eseguire una volta

    node experiments/desktop.js --extend

Aprire l'indirizzo locale stampato dal terminale. Si avvia la campagna sui fondamenti. Il pannello permette di avviare anche le altre. Al termine premere Ctrl+C per fermare il servizio.

## Controllo degli archivi

    node experiments/audit_lab.js experiments/results/laboratorio
    node experiments/projection_lab.js --audit experiments/results/proiezioni
    node experiments/extension_lab.js --audit experiments/results/fondamenti

Questi controlli verificano la coerenza degli archivi. Per rieseguire le prove, avviare le campagne dal pannello.
