'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const {collect,instance,trainingTerms}=require('./induction');
const {targets}=require('./transfer_study');
const {pack}=require('./memory');
const {adaptive}=require('./autopilot');
test('simultaneous substitution is independent of the name of the old binder',()=>{
  const t=['meet',['cl','A'],['cl','B']];
  const f=instance('(all B S (same (cl B) B))',t);
  assert.equal(f,'(all A S (all B S (same (cl (meet (cl A) (cl B))) (meet (cl A) (cl B)))))');
  assert.throws(()=>instance('(all A O (open A))',t));
});
test('a family retains its origins, with disjoint training and transfer syntax',()=>{
  const a=collect(['INT_SUB','CL_EXT']);
  const c=a.families.find(x=>x.source==='(all A S (same (cl A) A))');
  assert.deepEqual(c.origins.map(t=>t.root),['INT_SUB','CL_EXT']);
  assert.ok(c.origins.every(x=>x.path.length));
  assert.equal(c.variants.length,trainingTerms().length);
  const known=new Set(a.families.flatMap(f=>[f.source,...f.variants]));
  const external=targets(a);
  assert.ok(external.length>0&&external.every(t=>!known.has(t)));
  assert.throws(()=>collect(['INT_SUB','INT_SUB']));
  assert.throws(()=>collect(['unknown']));
});
test('adaptive replay rejects a fabricated notebook before starting Lean',()=>{
  const book=pack([require('./abstract_example.json').training]);
  book.entries[0].template='(all A S (open A))';
  assert.throws(()=>adaptive([{root:'DISC'}],1,book),/modificati/);
});
