'use strict';
const corpus=require('../studio/corpus.json');
const inspect=require('./corpus_audit');
function render({summary,report}){
  const lines=[
    '# Universalità delle formule MDA/1',
    '',
    'Il controllo riguarda le formule concrete di studio/corpus.json. Una proprietà può essere significativa anche se non vale su tutti gli spazi. La colonna del testimone riporta un modello verificato, senza asserire la minimalità.',
    '',
    'Controllato con Lean 4.19.0. Il rapporto JSON registra la build esatta.',
    '',
    'Riproduzione dalla radice con `LEAN=lean node experiments/audit_report.js`. Per leggere formule canoniche, assiomi e impronte usare `LEAN=lean node experiments/corpus_audit.js`.',
    '',
    '| ID | Voce | Esito | Regola o testimone |',
    '|---|---|---|---|'
  ];
  for(const [i,r] of report.results.entries()){
    const item=corpus[i],w=r.witness;
    const label={'lean-verified':'Universale','lean-refuted':'Non universale'}[r.status]||'Aperta';
    const detail=w?.kind==='convergent-sequence'?'Successione con il limite su ℕ':
      w?'n = '+w.n+', aperti `'+JSON.stringify(w.opens)+'`':r.proof?.method||'—';
    lines.push('| '+[item.id,item.name,label,detail].join(' | ')+' |');
  }
  lines.push('','## Lettura dei risultati','',
    'Implicazioni controllate a partire dalla premessa sempre vera ∀ x, x = x. Le prove universali producono direttamente la conclusione indipendente dalla premessa. I testimoni finiti passano da MDACheck e dal teorema Transfer.reject. Per LCONN, LocalConnection.lean dimostra anche che ogni spazio su un dominio enumerabile con una lista finita soddisfa la formula.',
    '',
    'Questo controllo non misura la fedeltà dei nomi e delle convenzioni alle fonti bibliografiche, la novità o la decidibilità di tutte le implicazioni fra le proprietà.',
    '',
    '## Conteggi','');
  for(const [status,ids] of Object.entries(summary))lines.push('- '+status+' · '+ids.length);
  return lines.join('\n')+'\n';
}
module.exports=render;
if(require.main===module)process.stdout.write(render(inspect()));
