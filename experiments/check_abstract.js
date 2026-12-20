'use strict';
const assert=require('node:assert/strict');
const {withVerifier}=require('./verify_discovery');
const {refine}=require('./abstract');
const generic=require('./abstract_example.json');
const restricted=require('./refine_example.json');
withVerifier((run,learn)=>{
  const first=refine(generic,run,learn);
  assert.equal(first.initial.status,'lean-verified');
  assert.deepEqual(first.generalization.verifiedInstances,[1,2,3,4]);
  assert.equal(first.generalization.matches[4].matched,false);
  for(const [input,key] of [[restricted,'O'],
    [JSON.parse(JSON.stringify(restricted).replaceAll('cl A','temp A').replaceAll('int ','cl ').replaceAll('temp A','int A').replaceAll('meet ','join ')),'C']]){
    const r=refine(input,run,learn);
    assert.equal(r.initial.status,'lean-refuted');
    assert.equal(r.initial.witness.n,2);
    assert.deepEqual(r.repairs.searches[0].minimal,[key]);
    assert.equal(r.alternatives[0].accepted,true);
    const g=r.alternatives[0].generalization;
    assert.equal(g.status,'lean-verified');
    assert.deepEqual(g.verifiedInstances,[1,2,3]);
    assert.ok(g.matches[3].missing);
  }
  console.log('One general schema, two false generalizations repaired, both negative controls excluded');
},{countermodels:true});
