'use strict';
const assert=require('node:assert/strict');
const {campaign}=require('./autopilot');
const {withVerifier}=require('./verify_discovery');
const roots=['CL_ID','T1','OPEN_UNION'];
const manual=[
 ['(all A S (open A))','(ex A C (open A))'],
 ['(all A C (open A))','(ex A C (open A))'],
 ['(all A O (open A))','(ex A S (open A))'],
 ['(all F F (same (@union F) (@union F)))','(ex F F (same (@union F) (@union F)))'],
 ['(ex A O (all B S (sub B A)))','(ex A S (all B C (sub B A)))'],
 ['(all x X (all A S (in x A)))','(all x X (ex A O (in x A)))']
].map(([left,right])=>({left,right}));
withVerifier(run=>{
  const controls=run(manual);
  for(const r of controls.results)assert.equal(r.status,'lean-verified',JSON.stringify(r));
  const invalid=run([{left:'(all x X (eq x x))',right:'(ex x X (eq x x))'}]).results[0];
  assert.equal(invalid.status,'lean-refuted');
  assert.equal(invalid.witness.n,0);
  console.log('Binder checks',controls.results.length,'empty carrier rejected invalid implication');
  const a='(all x X (closed (sing x)))', b='(all x X (open (sing x)))';
  const c='(ex z X (closed (sing z)))', d='(ex z X (open (sing z)))';
  const t2=require('../studio/corpus.json').find(row=>row.id==='T2').formula;
  const infinite=run([[a,b],['(and '+a+' '+c+')','(or '+b+' '+d+')'],
    [a,'(all A S (open A))'],[a,t2]].map(([left,right])=>({left,right})));
  for(const r of infinite.results){
    assert.equal(r.status,'lean-refuted',JSON.stringify(r));
    assert.equal(r.witness.kind,'cofinite-N');
  }
  console.log('Cofinite Nat',infinite.results.length);
  for(const root of roots){
    const {graph:g}=campaign({root});
    const result=run(g.queries.map(([a,b])=>({left:g.formulas[a],right:g.formulas[b]})));
    const counts={};
    for(const [i,r] of result.results.entries()){
      const [a,b]=g.queries[i];
      assert.deepEqual([r.left,r.right],[g.formulas[a],g.formulas[b]]);
      if(r.status==='lean-verified')assert.notEqual(g.matrix[a][b].status,'refuted');
      if(r.status==='lean-refuted')assert.notEqual(g.matrix[a][b].status,'proved');
      if(r.proof?.method==='binder')assert.equal(r.status,'lean-verified',JSON.stringify(r));
      counts[r.status]=(counts[r.status]||0)+1;
    }
    console.log(root,counts);
  }
},{countermodels:true});
