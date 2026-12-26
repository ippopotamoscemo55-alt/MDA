'use strict';
const assert=require('node:assert/strict'),test=require('node:test');
const x=require('./instances');
const base='(all A S (all B S (sub (int (meet A B)) (meet A (int B)))))';
const target='(all A S (all B S (sub (int (meet B A)) (meet B (int A)))))';
test('matching is simultaneous, with repeated names and fixed sort checks',()=>{
  assert.deepEqual(x.match(base,target).bindings,[['A','B'],['B','A']]);
  assert.equal(x.match(base,target.replace('(meet B (int A))','(meet A (int A))')),null);
  assert.equal(x.match(base.replace('A S','A O'),target),null);
  assert.throws(()=>x.match(base,target.replace('meet B A','meet B Z')));
  assert.equal(x.find(base,[base]),undefined);
  const plan=x.match(base,target);
  assert.match(x.instance(plan).source,/MDA.ParallelSubst.reuse/);
  plan.bindings[0][1]=['invalid','A'];assert.throws(()=>x.instance(plan));
});
test('failed or misbound specialization falls back to original target',()=>{
  const direct=ts=>({results:ts.map(right=>({right,status:'limit'})),stats:{batches:1,reused:0}});
  for(const status of ['lean-verified','unverified']){
    direct.instances=()=>({results:[{right:base,status}],stats:{batches:1,reused:0}});
    const report=x.route([target],direct,[base]);
    assert.deepEqual(report.results,[{right:target,status:'limit'}]);
  }
});
test('scope, fixed benchmark and direct solver limits are reproducible',()=>{
  const q=x.benchmark();
  assert.equal(q.length,24);
  assert.equal(q.filter(t=>t.direct==='limit').length,8);
  assert.ok(q.every(p=>!x.catalogue().includes(p.target)));
});
