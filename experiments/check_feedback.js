'use strict';
const assert=require('node:assert/strict');
const {campaign,adaptive}=require('./autopilot');
const configs=['CL_ID','T1','OPEN_UNION'].map(root=>({root}));
configs.push({root:'CL_ID',cycles:2,questions:3});
const reports=adaptive(configs,10);
let changes=0,divergence=0;
for(const r of reports){
  const g=r.graph, plain=campaign(r.config);
  assert.deepEqual(r.history[0].steps,plain.history[0].steps);
  assert.equal(g.formal.results.length,Math.min(10,g.queries.length));
  assert.equal(r.checkpoint,undefined);
  let index=0;
  for(const h of r.history){
    assert.equal(h.feedback.start,index);
    index=h.feedback.end;
    changes+=h.feedback.changed.length;
  }
  assert.equal(index,g.formal.results.length);
  for(const m of g.models.filter(m=>m.world.kind==='cofinite-N')){
    const [a,b]=g.queries[m.query];
    assert.deepEqual(m.values,g.formulas.map((_,i)=>i===a?true:i===b?false:null));
  }
  const counts={};
  for(const [i,v] of g.formal.results.entries()){
    const [a,b]=g.queries[i];
    assert.deepEqual([v.left,v.right],[g.formulas[a],g.formulas[b]]);
    counts[v.status]=(counts[v.status]||0)+1;
    if(v.status==='lean-verified'||v.status==='lean-refuted'){
      assert.equal(g.matrix[a][b].leanQuery,i);
      assert.equal(g.matrix[a][b].status,v.status==='lean-verified'?'proved':'refuted');
    }
  }
  for(const [a,row] of g.matrix.entries())for(const [b,v] of row.entries())
    if(v.leanQuery!==undefined)assert.deepEqual(g.queries[v.leanQuery],[a,b]);
  const different=JSON.stringify(g.queries)!==JSON.stringify(plain.graph.queries);
  divergence+=Number(different);
  console.log(r.config.root,counts,'changed per round',r.history.map(h=>h.feedback.changed.length),'questions differ',different);
}
assert.ok(changes>0);
assert.ok(divergence>0);
assert.ok(reports[1].graph.formal.results.some(r=>r.status==="lean-refuted"&&r.witness.kind==="cofinite-N"));
console.log({changes,divergence});
