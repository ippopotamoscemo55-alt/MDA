# Riuso mediante sostituzione simultanea

Il registro istanze.json raccoglie 28 obiettivi distinti. I primi quattro
provengono dalle previsioni della coda ternaria. I 24 successivi sono prove
di regressione costruite dalle leggi di partenza scambiando le variabili e
applicando catene di interno e chiusura di lunghezza 0, 2 o 7.

Ogni voce di results riporta l'enunciato, il testo della premessa,
le sostituzioni, gli assiomi e gli identificatori di lotto e teorema.
Il campo direct contiene la previsione del motore modale senza riuso.
In otto casi generati tale previsione è limit. La regola di riuso ha
prodotto una prova Lean per tutti e 28 i casi. Non si può desumere
da questo esperimento un'accelerazione generale o una novità matematica.

La legge

    int(A ∩ B) ⊆ A ∩ int(B)

si applica ad A e B ∩ C, per esempio, ottenendo

    int(A ∩ (B ∩ C)) ⊆ A ∩ int(B ∩ C).

Il motore confronta gli alberi sintattici. Le occorrenze della stessa
variabile devono corrispondere allo stesso termine. Le immagini delle
variabili si valutano nell'assegnazione originale. Scambiare A e B è
quindi possibile senza perdere il valore iniziale di A.

## Riproduzione

Dalla radice del repository, con Node.js e Lean 4.19.0, eseguire

    node experiments/check_instances.js --archive

Il comando ricompila le dipendenze in studio/lean e genera una cartella
separata con le loro copie e i certificati. I file Batch*.lean qui presenti
sono i sorgenti dei lotti accettati. Il controllo include tre mutazioni
rifiutate e un confronto con una formula falsa. I file Lean salvati
nelle campagne precedenti non vengono eseguiti come input.
