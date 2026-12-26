'use strict';
// Each phase exits before the next loads the notebook.
const assert=require('node:assert/strict');
const path=require('node:path');
const {execFileSync}=require('node:child_process');
const invoke=(name,input)=>JSON.parse(execFileSync(process.execPath,[path.join(__dirname,name+'.js')],{
  input:JSON.stringify(input??{}),encoding:'utf8',maxBuffer:16*1024*1024
}));
function audit(mined,study,live){
  assert.equal(mined.survey.roots.length,49);
  assert.ok(mined.rules.length>=5);
  for(const rule of mined.rules){
    const trial=mined.trials[rule.trial];
    assert.equal(trial.result.initial.status,'lean-refuted');
    assert.ok(trial.training.length>=2);
    assert.ok(trial.training.every(f=>mined.evidence.results.some(r=>
      r.right===f&&r.status==='lean-verified'&&r.universal)));
  }

  assert.equal(study.memory.digest,mined.book.digest);
  assert.ok(study.counts.memoryOnly>0&&study.counts.refuted>0);
  const targets=require('./transfer_study').targets(mined.survey);
  assert.deepEqual(study.memory.targets.map(t=>t.source),targets);
  for(const [i,t] of study.memory.targets.entries()){
    if(!t.dependency)continue;
    const {attempt,instance,batch}=t.dependency;
    const {result}=study.memory.attempts[attempt];
    const reports=result.generalization?[result.generalization]:
      result.alternatives.filter(r=>r.accepted).map(r=>r.generalization);
    const proof=reports.find(r=>r.batch===batch);
    assert.ok(proof.verifiedInstances.includes(instance));
    assert.equal(proof.matches.find(m=>m.id===instance).source,t.source);
    assert.notEqual(study.direct.results[i].status,'lean-refuted');
  }
  console.log('Rules',mined.rules.length,'transfer',study.counts);
  const g=live.graph;
  assert.ok(g.formal.replays.length);
  assert.ok(g.formal.replays.every(r=>r.digest===mined.book.digest));
  let restored=0;
  g.formal.results.forEach((r,i)=>{
    if(!r.memory)return;
    const {index,replay}=r.memory;
    const v=g.formal.replays[replay].targets[index];
    const [a,b]=g.queries[i];
    assert.equal(v.status,'lean-verified');
    assert.equal(v.source,g.formulas[b]);
    assert.equal(g.matrix[a][b].memoryQuery,i);
    assert.equal(g.matrix[a][b].leanQuery,undefined);
    assert.equal(g.matrix[a][b].status,'proved');
    restored++;
  });
  assert.ok(restored>0);
  console.log('Adaptive recoveries',restored);
}
module.exports=audit;
if(require.main===module){
  const mined=invoke('induction');
  const study=invoke('transfer_study',mined);
  const live=invoke('autopilot',{book:mined.book,feedback:true,leanBudget:8,config:{
    source:'(all A S (all B S (sub (cl (meet (cl A) (cl B))) (meet (cl A) (cl B)))))',
    questions:8,cycles:2}});
  audit(mined,study,live);
}
