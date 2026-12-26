'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const x=require('./extension'),lab=require('./extension_lab');
const a=x.agenda();
test('projection failures select opposite restricted domains and one common body',()=>{
  assert.deepEqual(a.rows.map(r=>r.choice.d),['O','C']);
  assert.deepEqual(a.rows[0].choice.body,a.rows[1].choice.body);
  for(const r of a.rows){
    assert.ok(r.choice.big.fail.length&&!r.choice.tiny.fail.length);
    assert.ok(r.choice.h&&r.stats.proposals>r.stats.separated);
    assert.equal(r.choice.old,require('./abduction').guard(r.pair.t,[]));
    assert.deepEqual(a.bridges[r.direct].left.goal,r.pair.t);
    assert.deepEqual(a.bridges[r.normal].left,x.lift(r.choice));
    for(const j of [r.normal,r.direct])assert.deepEqual(a.bridges[j].right,a.graph.vertices[3]);
  }
});
test('all directed questions distinct and open statuses block classification',()=>{
  const keys=[...a.graph.paths,...a.graph.rejections].map(t=>[t.i,t.j].join(':'));
  assert.equal(new Set(keys).size,30);
  const reports={};
  for(const [k,[plans,,,status]] of Object.entries(lab.requests(a)))reports[k]={results:plans.map(()=>({status}))};
  assert.deepEqual(lab.classify(a,reports).classes,[[0],[1,2,4],[3],[5]]);
  reports.counter.results[0].status='unverified';
  assert.equal(lab.classify(a,reports).complete,false);
});
test('a witness that does not distinguish the spaces cannot license an extension',()=>{
  const p=a.rows[0].pair;
  assert.equal(x.search({pair:{...p,large:p.small}}).choice,null);
  assert.deepEqual(require('./desktop').job('extend'),{extension:true});
});
