'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const x=require('./instances'),bank=x.catalogue();
const {withModal}=require('./modal_verify');
const {solve}=require('./modal');
const forecast=require('./continua').queue().flatMap(j=>j.forecast.map(q=>q.right));
const existing=[...new Set(forecast)].filter(q=>x.find(q,bank));
const samples=x.benchmark();
assert.equal(existing.length,4);assert.equal(samples.length,24);
const targets=existing.concat(samples.map(p=>p.target));
assert.equal(new Set(targets).size,targets.length);
const hard=samples.filter(p=>p.direct==='limit');
assert.equal(hard.length,8);
withModal(run=>{
  const proof=x.route(targets,run,bank);
  for(const [i,t] of proof.results.entries()){
    assert.equal(t.status,'lean-verified',t.diagnostic);
    assert.equal(t.right,targets[i]);assert.equal(t.proof.method,'parallel');
  }
  const bad=structuredClone(hard[0]);
  bad.bindings[0][1]='A';
  const swap=structuredClone(samples[0]);
  swap.bindings[1][1]=swap.bindings[0][1];
  const mismatch={...samples[0],target:samples[1].target};
  assert.ok(run.instances([bad,swap,mismatch]).results.every(r=>r.status==='unverified'));
  const pilot=x.route([existing[0],'(all A S (all B S (sub A B)))'],run,bank);
  assert.deepEqual(pilot.results.map(r=>r.status),['lean-verified','lean-refuted']);
  console.log('4 pre-existing targets, 24 generated, 8 above the direct limit, 3 altered proofs rejected');
  if(process.argv.includes('--archive')){
    const root=fs.mkdtempSync(path.resolve('MDA-ricerca-istanze-'));
    const {sources,...report}=proof;
    for(const [k,v] of Object.entries(sources))fs.writeFileSync(path.join(root,'Batch'+k+'.lean'),v);
    for(const f of Object.keys(proof.dependencies))fs.copyFileSync(path.join(__dirname,'../studio/lean',f),path.join(root,f));
    const direct=targets.map(t=>solve(t).status);
    fs.writeFileSync(path.join(root,'istanze.json'),JSON.stringify({existingCount:existing.length,direct,...report},null,2));
    console.log(root);
  }
},{instances:true,exportSources:true});
