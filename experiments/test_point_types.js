'use strict';
const test=require('node:test'), assert=require('node:assert/strict');
const p=require('./point_types'), run=require('./lemma_queue');
const e=require('../studio/engine')(require('../studio/spaces.json'));
const O='(open (sing x))', C='(closed (sing x))';
const all=a=>'(all x X '+a+')', ex=a=>'(ex x X '+a+')';
const D=all(O), T=all(C), truth=all('(eq x x)');
const and=(a,b)=>'(and '+a+' '+b+')', neg=a=>'(not '+a+')';
const q=(left,right)=>({left,right});
test('exact support universe, including the empty space',()=>{
  assert.deepEqual(p.profile(truth).sort((a,b)=>a-b),[0,1,3,4,5,6,7,8,9,11,12,13,14,15]);
  assert.equal(p.decide(truth,ex('(eq x x)')).world.witness.n,0);
});
test('finite blind spot and both infinite witnesses',()=>{
  assert.equal(p.decide(D,T).status,'proved');
  const r=p.decide(T,D);
  assert.deepEqual(r.failures,[4,12]);
  assert.ok(p.replay(T,D,r.world));
  assert.ok(!p.replay(D,T,r.world));
  assert.ok(!p.replay(T,D,{...r.world,isolatedSummand:true}));
  assert.equal(p.decide(and(T,ex(O)),D).world.isolatedSummand,true);
});
test('unsupported syntax cannot masquerade as an exact theorem',()=>{
  for (const f of ['(all x X (all y X (eq x y)))','(all A S (open A))',
    '(all x X (closed (cl (sing x))))']) assert.equal(p.decide(f,D),null);
  assert.throws(()=>p.profile(O));
});
test('all finite supports against concrete evaluator and independent checker',()=>{
  let count=0;
  for(let i=0;i<16;i++){
    const terms=[0,1,2,3].filter(t=>i&(1<<t)).map(t=>and(t&1?O:neg(O),t&2?C:neg(C)));
    const f=terms.reduce((a,b)=>'(or '+a+' '+b+')','(not (eq x x))');
    for(const s of [all(f),ex(f),all('(ex y X (iff '+f+' (closed (sing y))))')]){
      const profile=p.profile(s), tree=e.validate(e.parse(s));
      for(const m of e.models){
        assert.equal(profile.includes(p.support(m)),e.decide(tree,m,{left:3000000}));
        count++;
      }
      for(const r of [p.decide(truth,s),p.decide(s,neg(truth))])
        assert.notEqual(r.status,'review');
    }
  }
  assert.equal(count,8928);
});
test('parent replay and conservative handling of mixed parents',()=>{
  const questions=[q(T,and(D,T)),q(D,T),q(T,and(D,'(all A S (open A))'))];
  const r=run({questions,budget:10,exact:true});
  assert.deepEqual(r.roots.map(x=>x.status),['refuted','proved','review']);
  assert.equal(r.nodes[r.roots[0].source].world.mask,4);
  assert.equal(run({questions,budget:10}).resolved,0);
});
test('synthesize a nonvacuous missing hypothesis and check both factors',()=>{
  const left=all('(or '+O+' '+C+')'), right=T;
  const out=p.repairs(left,right);
  assert.ok(out.length);
  for(const {h,keep,check} of out){
    assert.equal(check.status,'proved');
    assert.ok(keep.some(Boolean));
    assert.equal(p.decide(h,right).status,'refuted');
    assert.equal(p.decide(and(left,h),right).status,'proved');
  }
  const fixes=p.repairs(T,D);
  assert.deepEqual(fixes.map(f=>f.allowed),[11,9]);
  assert.deepEqual(fixes[1].weakerAlternatives,[11]);
  assert.equal(fixes[0].h,all('(imp '+C+' '+O+')'));
  assert.deepEqual(p.repairs(D,T),[]);
});
test('complete grid of local universal predicates',()=>{
  const forms=Array.from({length:16},(_,i)=>{
    const terms=[0,1,2,3].filter(t=>i&(1<<t)).map(t=>and(t&1?O:neg(O),t&2?C:neg(C)));
    return all(terms.reduce((a,b)=>'(or '+a+' '+b+')','(not (eq x x))'));
  });
  const questions=forms.flatMap(a=>forms.map(b=>q(a,b)));
  const base=run({questions,budget:256,size:5});
  const full=run({questions,budget:256,size:5,exact:true});
  assert.equal(full.resolved,256);
  const counts={};
  for(const [i,r] of full.roots.entries()){
    if(base.roots[i].status!=='open') assert.equal(base.roots[i].status,r.status);
    const n=full.nodes[r.deps[0]];
    const k=n.world?.kind || n.status;
    counts[k]=(counts[k]||0)+1;
  }
  console.log({baseline:base.resolved,counts});
});
