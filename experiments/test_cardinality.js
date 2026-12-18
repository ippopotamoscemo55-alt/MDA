'use strict';
const test=require('node:test'), assert=require('node:assert/strict');
const run=require('./lemma_queue');
const engine=require('../studio/engine')(require('../studio/spaces.json'));
const checker=require('../studio/checker')(engine);
const create=require('./cardinality');
const V='(all x X (all y X (eq x y)))', E='(ex x X (eq x x))';
const U='(all A O (closed A))', D='(all A S (open A))';
const and=(a,b)=>'(and '+a+' '+b+')';
const q=(left,right)=>({left,right});
const batch=questions=>run({questions,exact:true,budget:100});
function bound(k) {
  const names=['x','y','z','w','v'].slice(0,k+1);
  const pairs=names.flatMap((x,i)=>names.slice(i+1).map(y=>'(eq '+x+' '+y+')'));
  return names.reduceRight((s,x)=>'(all '+x+' X '+s+')',pairs.reduce((a,b)=>'(or '+a+' '+b+')'));
}
test('empty, singleton, dual direction and cap',()=>{
  const domain=create(engine,checker);
  assert.equal(domain.decide(V,U,0),null);
  assert.equal(domain.decide(V,U,1).status,'proved');
  assert.equal(domain.decide(U,V,3),null);
  assert.equal(domain.decide(V,E,1).witness.n,0);
  assert.equal(domain.decide(U,'(not '+E+')',3),null);
  assert.equal(domain.decide(D,'(or (not '+V+') '+U+')',1).status,'proved');
  assert.equal(domain.decide(bound(4),U,5),null);
});
test('all labelled topologies and replay against the original parent',()=>{
  const r=batch([q(bound(3),'(all A S (sub (int A) (cl A)))'),q(bound(2),and(U,D))]);
  assert.deepEqual(r.roots.map(x=>x.status),['proved','refuted']);
  assert.deepEqual(r.nodes[0].cases.map(c=>r.cardinality.lemmas[c.p].values.length),[1,1,4,29]);
  assert.equal(r.nodes[r.roots[1].source].witness.n,2);
  assert.equal(r.roots[1].evidence.status,'confirmed');
});
test('no generalization from an incomplete evaluation',()=>{
  const domain=create(engine,{arena:()=>()=>{throw Error('Budget di ricontrollo esaurito')}});
  assert.equal(domain.decide(V,U,3),null);
  assert.equal(domain.lemmas[0].uniform,null);
});
test('mixed predicates cannot make the fresh case disappear',()=>{
  const domain=create(engine,checker);
  for(const a of ['(all x X (all y X (or (eq x y) (open (sing x)))))',
    '(ex x X (ex y X (not (eq x y))))','(iff '+U+' '+V+')'])
    assert.equal(domain.decide(a,D,3),null);
  assert.equal(domain.decide('(not (ex x X (ex y X (not (eq x y)))))',D,3).status,'proved');
});
test('reuse on held-out premises, charge all tables including new ones',()=>{
  const questions=[V,and(V,E),and(V,'(not '+E+')'),and(U,V)].flatMap(a=>
    [U,D,'(all A C (open A))','(all A S (same (cl A) A))'].map(b=>q(a,b)));
  const shared=batch(questions), singles=questions.map(x=>batch([x]));
  assert.equal(shared.resolved,16);
  assert.ok(shared.roots.every(x=>x.status==='proved'));
  assert.deepEqual(shared.roots.map(x=>x.status),singles.map(x=>x.roots[0].status));
  const separate=singles.reduce((s,x)=>s+x.cardinality.stats.evaluations,0);
  assert.ok(shared.cardinality.stats.evaluations<separate);
  console.log({separate,shared:shared.cardinality.stats});
});
test('independent bit-mask semantics checks every decision on the catalogue',()=>{
  const pool=[V,E,U,D,bound(2),bound(3),and(V,U),'(not '+V+')','(iff '+V+' '+E+')',
    '(all A S (same (cl A) A))','(all x X (ex y X (not (eq x y))))'];
  const domain=create(engine,checker);
  const values=pool.map(s=>engine.models.map(m=>engine.decide(engine.validate(engine.parse(s)),m,{left:3000000})));
  let count=0;
  for(const [i,a] of pool.entries()) for(const [j,b] of pool.entries()) {
    const r=domain.decide(a,b,3);
    if(!r) continue;
    assert.equal(r.status==='proved',!values[i].some((v,k)=>v&&!values[j][k]));
    count++;
  }
  assert.ok(count>30);
  console.log({count});
});
