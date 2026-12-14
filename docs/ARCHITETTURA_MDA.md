# MDA Studio · Dalla definizione alla ricerca

Una radice custodisce una definizione. Una mossa specifica quale parte modificare. Una variazione conserva la parentela e può diventare il punto di partenza di una nuova esplorazione. Un ponte collega due rami senza cancellarne la storia. Il criterio di successo è poter ricostruire perché un ramo esiste, che cosa distingue e quali prove lo sostengono.

## Dati e responsabilità

```mermaid
flowchart TD
 A[Archivio SQLite in lettura] --> B[Proiezione compressa]
 B --> C[Rete storica]
 C --> D[Radice o variazione scelta]
 I[Formula utente] --> E[Compilatore MDA/1]
 D --> E
 E --> F[Generatore ricorsivo]
 F --> G[Valutatore finito]
 G --> H[Controllo indipendente del modello]
 H --> J[Registro delle evidenze]
 J --> K[Selezione M9]
 K -->|Nuova ipotesi| E
 J --> L[Rami locali e ponti]
 L --> D
 L --> M[Archivio JSON]
 J --> N[Certificato Lean esportabile]
```

[atlas.py](../studio/atlas.py) legge in transazione la proiezione della rete. Il documento Drive di riferimento ha impronta SHA-256 `13afdf939a0ea70e85de06a176952c81b98efc10181a2c82b9b38fd3d69005ea`. Il file autonomo incorpora 40 radici, 480 mosse, 1.035 variazioni, 84 checkpoint, 2.128 ponti, 1.022 cambiamenti e 25 compiti. Conservare il ponte BASE-M4-V100 → BASE-M12-V20 con destinazione assente finché si chiarisce la fonte. La copia non si sincronizza con Drive.

[build.py](../studio/build.py) assembla l'applicazione. [network.js](../studio/network.js) tratta i nuovi rami come uno strato separato. IndexedDB è locale al profilo. L'archivio MDA-NET/1 conserva origine, configurazioni, identificativi e risultati. Il ripristino ricalcola le ricerche. Il file JSON è il mezzo di trasferimento tra dispositivi. Una pagina sospesa da Android può interrompere un calcolo. Per l'uso ordinario non occorrono server, account dopo il download, chiavi o modelli remoti.

## Linguaggio e ciclo

[engine.js](../studio/engine.js) analizza espressioni prefisse, verifica tipi e legami, applica riscritture e sviluppa le produzioni entro limiti espliciti. Esempio riproducibile nel laboratorio, inserendo la prima riga nella grammatica e la seconda nella formula.

```text
gen Orbita S = (cl (Orbita $a)) | (neg (Orbita $a))
(all A S (same (Orbita A) A))
```

La foglia iniziale rappresenta l'argomento. Ogni passo può applicare chiusura o complemento e riaprire la stessa produzione. Alla profondità tre si ottengono 15 posizioni nell'albero prima di eventuali identificazioni semantiche. Il [manuale](../studio/README.md) descrive anche la mutua ricorsione. L'utente definisce le produzioni. Il motore genera composizioni e ipotesi entro questo vocabolario. L'invenzione e la validazione automatica di nuovi operatori primitivi restano da realizzare.

Le schede T0, T1, T2, T3, T4, CHIU, INT, FRON, DENS, ISOL, DER e CONN sono punti di ingresso eseguibili. Leggere sempre la formula effettiva, soprattutto per le convenzioni di regolarità e normalità. Le altre radici mantengono il testo e accettano associazioni manuali. Un collegamento a una formula resta una scelta di modellazione.

[research.js](../studio/research.js) distingue rinomina di variabili legate, uguaglianza della firma sui modelli osservati e implicazione in ciascun verso. La priorità favorisce conflitti da esaminare, nuove firme e controesempi controllati. [checker.js](../studio/checker.js) usa insiemi al posto delle maschere di bit, condividendo il parser. Verifica la topologia, la verità della premessa e la falsità della conclusione. I controlli proposizionali trattano le sottoformule come atomi. Un conflitto esclude il rilancio automatico.

### Come la rete decide quale domanda porre dopo

Dopo un controesempio confermato a P ⇒ Q, M9 confronta sei ipotesi H predefinite. Scarta i profili incompleti. Richiede che P ∧ H elimini tutti i controesempi osservati e conservi almeno due modelli, ma meno di P. Richiede inoltre che H da sola fallisca l'implicazione verso Q in almeno un modello. Preferisce l'ipotesi che conserva più modelli. Con il rilancio attivo esegue al massimo un seguito per ricerca iniziale. Il limite contiene la crescita e lascia ispezionabili i tentativi scartati attraverso il ricalcolo.

```mermaid
flowchart TD
 A[Implicazione candidata] --> B{Controesempio trovato}
 B -->|No| C[Esito limitato al campione o inconclusivo]
 B -->|Sì| D{Secondo controllo}
 D -->|Discorde| E[Revisione]
 D -->|Risorse esaurite| F[Da verificare]
 D -->|Concorde| G[Confutazione nel modello]
 G --> H[Certificato finito]
 G --> I[Nuova ipotesi M9]
 J[Dimostrazione generale separata] --> K[Compilazione Lean]
 H --> K
```

## Verifica riproducibile

La [campagna T1](../studio/examples/campagna-T1.json) usa 47 spazi fino a quattro punti, incluso il vuoto, profondità tre e limite di 30 nodi per ricerca. Dodici partenze e sette seguiti producono 166 nodi e 66 certificati, di cui 62 distinti per impronta. T4 raggiunge il limite. Nessuna stima di novità scientifica segue da questi numeri.

[Separation.lean](../studio/lean/Separation.lean) contiene quattro risultati generali nella struttura locale Space, tra cui due caratterizzazioni ottenute anticipando quantificatori. [check.py](../studio/lean/check.py) compila con Lean 4.19.0, controlla un caso negativo e produce le [ricevute](../studio/lean/audit.json). L'app confronta le impronte dei sorgenti. Lean viene eseguito separatamente. La traduzione dalla formula al sorgente resta da certificare, così come la corrispondenza con Mathlib e con il testo originale. Nessun aggiornamento automatico dei verdetti editoriali.

## Criteri di confronto

- [FunSearch](https://deepmind.google/blog/funsearch-making-new-discoveries-in-mathematical-sciences-using-large-language-models/) separa proposta e valutazione. MDA usa produzioni tipate e selezione deterministica su modelli finiti.
- [Lean](https://lean-lang.org/doc/reference/latest/Introduction/) fornisce il controllo esterno delle prove. Conservare l'enunciato esatto e le dipendenze rende possibile una revisione indipendente.
- [Formal Conjectures](https://arxiv.org/abs/2605.13171) offre un riferimento per valutazioni su problemi esterni. Qui manca ancora una valutazione cieca su un insieme indipendente.

Il prossimo traguardo misurabile è riprodurre le stesse conclusioni con una semantica formalizzata in Lean e un campione di controllo separato dal campione usato per scegliere H.
