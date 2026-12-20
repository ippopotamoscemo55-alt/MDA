'use strict';
const assert=require('node:assert/strict');
const network=require('./network');
const example=require('./network_example.json');
const js=network.explore(example);
const queries=example.formulas.flatMap((_,i)=>example.formulas.flatMap((_,j)=>i===j?[]:[[i,j]]));
const [checked]=network.certify([{formulas:example.formulas,queries,budget:0,leanBudget:queries.length}]);
assert.equal(checked.formal.results.length,30);
for(const [k,[a,b]] of queries.entries()){
  const entry=checked.formal.results[k];
  assert.equal(checked.matrix[a][b].leanQuery,k,JSON.stringify(entry));
  assert.equal(entry.status,js.matrix[a][b].status==='proved'?'lean-verified':'lean-refuted');
}
assert.equal(checked.formal.results.filter(r=>r.status==='lean-verified').length,12);
const extra=['(all A S (open A))','(ex x X (eq x x))','(all A S (closed A))'];
const [p,q,r]=extra;
const forms=['(and (imp '+p+' '+q+') (imp '+q+' '+r+'))','(imp '+p+' '+r+')',
  '(iff '+p+' '+q+')','(iff (not '+q+') (not '+p+'))'];
const [other]=network.certify([{formulas:forms,queries:[[0,1],[2,3]],budget:0,leanBudget:2}]);
for(const item of other.formal.results)assert.equal(item.status,'lean-verified',JSON.stringify(item));
console.log('Network: all 30 directions checked directly (12 proofs, 18 refutations) and 2 opaque logical rules');
