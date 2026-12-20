'use strict';
const assert=require('node:assert/strict');
const {repair}=require('./repair');
const network=require('./network');
const input=require('./repair_example.json');
const {searches,report}=repair(input);
assert.deepEqual(searches.map(s=>s.minimal),[['OO'],['CC'],['SC'],['OC'],['CC']]);
assert.equal(report.results.filter(r=>r.status==='lean-verified').length,7);
assert.equal(report.results.filter(r=>r.status==='lean-refuted').length,38);
for(const s of searches)for(const key of s.minimal){
  const node=s.nodes.find(n=>n.key===key);
  for(const parent of node.parents){
    const r=report.results[s.nodes.find(n=>n.key===parent).result];
    assert.equal(r.witness.n,2);
  }
}
console.log('5 minimal restrictions, 7 verified and 38 refuted');
const truth='(all x X (eq x x))';
const open='(all A S (open A))';
const inside='(all A S (open (int A)))';
const meet='(all A O (all B O (open (meet A B))))';
const c={formulas:[truth,inside,meet,open],queries:[[0,1],[1,2],[0,3]],
  budget:0,leanBudget:3};
const [first,again]=network.certify([c,{...c,queries:c.queries.slice().reverse()}]);
assert.equal(first.formal.stats.compiled,3);
assert.equal(again.formal.stats.reused,3);
for(const g of [first,again]){
  assert.equal(g.matrix[0][2].status,'proved');
  assert.equal(g.matrix[0][2].leanQuery,undefined);
  assert.equal(g.matrix[0][3].status,'refuted');
  assert.equal(g.formal.results[g.matrix[0][3].leanQuery].status,'lean-refuted');
  assert.equal(g.formal.results[g.matrix[0][1].leanQuery].status,'lean-verified');
}
console.log('2 networks, 3 verified entries reused, inferred path kept separate');
