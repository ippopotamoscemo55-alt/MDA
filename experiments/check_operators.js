'use strict';
const fs=require('node:fs'),path=require('node:path');
const assert=require('node:assert/strict');
const {discover,emit,pairs,apply,refine}=require('./operators');
const {withVerifier}=require('./verify_discovery');
const table=discover();
assert.equal(fs.readFileSync(path.resolve(__dirname,'../studio/lean/OperatorTable.lean'),'utf8'),emit());
assert.equal(table.words.length,14);
const questions=pairs(table.words);
const extra=['ikikikik','kninkik','nkninkininik','kkiniinknniik','nnnnnnnnnnnnnnnnnnnn'];
const engine=require('../studio/engine')([]);
const normalize=w=>require('./operators').word(engine.parse(apply(w))).short;
const equal=extra.map(w=>({left:'(all x X (eq x x))',
  right:'(all A S (same '+apply(w)+' '+apply(normalize(w))+'))'}));
withVerifier(run=>{
  const {history,candidate}=refine();
  assert.deepEqual(candidate,table);
  assert.deepEqual(history.map(s=>s.states),[1,2,10,14]);
  const challenges=history.flatMap(s=>s.failures);
  const attempts=run(challenges.map(x=>x.question));
  assert.equal(attempts.results.length,11);
  for(const [i,r] of attempts.results.entries()){
    assert.equal(r.status,'lean-refuted');
    assert.equal(r.witness.n,challenges[i].n);
  }
  const r=run(questions);
  assert.equal(r.results.length,91);
  const counts=[0,0,0,0];
  for(const entry of r.results){
    assert.equal(entry.status,'lean-refuted',JSON.stringify(entry));
    counts[entry.witness.n]++;
  }
  assert.deepEqual(counts,[0,49,38,4]);
  for(const entry of run(equal).results){
    assert.equal(entry.status,'lean-verified',JSON.stringify(entry));
    assert.equal(entry.proof.method,'operator-table');
  }
  console.log('14 representatives, 42 transitions, 91 pairwise refutations and 5 long identities checked');
},{countermodels:true});
