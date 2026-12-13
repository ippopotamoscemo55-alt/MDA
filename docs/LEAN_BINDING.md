# Verifica degli enunciati Lean

Ramo sperimentale basato su 62c6e6f. Il comando mda lean ID genera il modello. Conservare esattamente import, nome e tipo, sostituendo sorry con infer_instance, exact inferInstance oppure assumption. Solo queste tattiche sono ammesse per la promozione automatica. Per una prova articolata usare check_source senza aggiornare lo stato. Il controllo presuppone un ambiente Lean e una Mathlib attendibili. Non verifica la traduzione matematica della scheda.

Test isolati con python -m unittest discover -s tests -p test_lean_binding.py. Gli esiti del compilatore sono simulati tranne la verifica del comando mancante. Mancano il collaudo con Lean e la suite completa.

Prossimo passo: fissare le versioni di Lean e Mathlib, compilare T2 → T1 e controllare le dipendenze con #print axioms. Verificare che un cambio dell'enunciato invalidi il risultato. Prima di ampliare le tattiche, controllare il tipo elaborato e le dipendenze della dichiarazione. Non assegnare proved a partire dal solo esito del processo.
