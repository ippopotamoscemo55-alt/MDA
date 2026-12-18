'use strict';
const test=require('node:test'), assert=require('node:assert/strict');
const network=require('./network');
const E='(ex x X (eq x x))', U='(all A O (closed A))';
const V='(all x X (all y X (eq x y)))';
const and=(a,b)=>'(and '+a+' '+b+')';
const formulas=[and(and(E,U),V),and(E,U),E,and(U,E),U,V];
const queries=[[0,1],[1,2],[1,3],[3,1],[1,4],[2,1],[4,2],[2,5]];
const input={formulas,queries,budget:100};
test('transitive paths, quotient and removal of a premise',()=>{
  const g=network(input);
  assert.deepEqual(g.matrix[0][2].path,[0,1]);
  assert.deepEqual(g.classes,[[0],[1,3],[2],[4],[5]]);
  assert.ok(!g.covers.some(([a,b])=>a===0&&b===2));
  assert.deepEqual(g.covers,[[0,1],[1,2],[1,4]]);
  const edited=network({...input,queries:queries.slice(1),matrix:g.matrix});
  assert.equal(edited.matrix[0][2].status,'open');
});
test('stronger, weaker, incomparable and independent reuse of witnesses',()=>{
  const g=network(input), rel=(a,b)=>g.pairs.find(p=>p.a===a&&p.b===b).relation;
  assert.equal(rel(1,2),'stronger');
  assert.equal(rel(2,3),'weaker');
  assert.equal(rel(2,4),'incomparable');
  assert.equal(g.matrix[2][4].status,'refuted');
  assert.ok(!queries.some(([a,b])=>a===2&&b===4));
  assert.equal(g.matrix[2][0].status,'refuted');
});
test('a single direction is insufficient for strictness',()=>{
  const g=network({...input,queries:[[1,2]]});
  assert.equal(g.pairs.find(p=>p.a===1&&p.b===2).relation,'open');
  assert.equal(g.matrix[2][1].status,'open');
});
test('an infinite witness never evaluates unsupported formulas',()=>{
  const g=network({formulas:['(all x X (closed (sing x)))','(all x X (open (sing x)))',V,E],queries:[[0,1]],budget:2});
  assert.deepEqual(g.models[0].values,[true,false,null,true]);
  assert.equal(g.matrix[3][1].status,'refuted');
  assert.equal(g.matrix[2][1].status,'open');
});
test('zero budget, unsupported input and deterministic replay',()=>{
  assert.equal(network({...input,budget:0}).pending.length,queries.length);
  assert.throws(()=>network({...input,queries:[[0,6]]}));
  assert.deepEqual(network(input),network(JSON.parse(JSON.stringify(input))));
});
test('compare every inferred nontrivial direction with a separate run',()=>{
  const g=network(input);
  let implied=0,refuted=0,open=0;
  for(const [a,row] of g.matrix.entries()) for(const [b,r] of row.entries()) {
    if(a===b) continue;
    if(r.status==='open'){open++;continue}
    const direct=network({...input,queries:[[a,b]]}).campaign.roots[0];
    assert.equal(direct.status,r.status);
    if(r.status==='proved') implied++; else refuted++;
  }
  console.log({implied,refuted,open,models:g.models.length});
});
test('the agenda closes the last pair only with the domain argument',()=>{
  const example=require('./network_example.json');
  const g=network.explore({...example,rounds:20});
  assert.deepEqual(g.history.map(x=>[x.a,x.b,x.status]),[[0,5,'proved'],[5,4,'proved']]);
  assert.equal(g.agenda.length,0);
  assert.equal(g.matrix[5][4].status,'proved');
  assert.equal(g.matrix.flat().filter(x=>x.status==='proved').length,18);
  assert.equal(g.matrix.flat().filter(x=>x.status==='refuted').length,18);
  assert.equal(network.explore({...example,exact:false}).matrix[5][4].status,'open');
  assert.equal(g.work.nodes,g.history.reduce((total,x)=>total+x.work.nodes,g.initialWork.nodes));
  assert.equal(network.explore({...example,budget:1,rounds:20}).history.length,0);
  assert.throws(()=>network.explore({...example,rounds:-1}));
});
