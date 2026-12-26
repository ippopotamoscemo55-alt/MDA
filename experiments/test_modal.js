'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const modal=require('./modal'),lean=require('./modal_lean'),audit=require('./modal_verify').audit;
const {cases}=require('./modal_benchmark');
const e=require('../studio/engine')(require('../studio/spaces.json'));
const checker=require('../studio/checker')(e);
const truth='(all x X (eq x x))';
const four='(all A S (all B S (sub (meet (meet (cl (meet A B)) (cl (meet A (neg B)))) (meet (cl (meet (neg A) B)) (cl (meet (neg A) (neg B))))) (meet A (neg A)))))';
function replay(f,w){
  const n=w.successors.length,opens=[];
  for(const [x,row] of w.successors.entries()){
    assert.ok(row.includes(x));
    for(const y of row)for(const z of w.successors[y])assert.ok(row.includes(z));
  }
  for(let m=0;m<2**n;m++){
    const set=w.successors.flatMap((_,i)=>m&(1<<i)?[i]:[]);
    if(set.every(x=>w.successors[x].every(y=>set.includes(y))))opens.push(set);
  }
  assert.equal(checker.check(truth,f,{n,opens}).status,'confirmed',f);
}
test('finite frames independently replay as explicit topologies',()=>{
  let yes=0,no=0;
  for(const {formula:f} of cases()){
    const s=modal.solve(f);
    if(s.status==='model'){replay(f,s.witness);no++;continue}
    assert.equal(s.status,'proof');
    const known=new Set();
    for(const r of s.rules){
      for(const d of r.deps)assert.ok(known.has(d));
      known.add(r.id);
    }
    assert.ok(s.final.every(d=>known.has(d)));
    for(const m of e.models.filter(m=>m.X.length<=3))
      assert.equal(e.decide(e.parse(f),m,{left:3000000}),true,f);
    yes++;
  }
  assert.deepEqual([yes,no],[52,32]);
});
test('four nonempty disjoint Boolean regions escape the old catalogue',()=>{
  const t=e.parse(four);
  for(const m of e.models.filter(m=>m.X.length<=3))assert.ok(e.decide(t,m,{left:3000000}));
  const r=modal.solve(four);
  assert.equal(r.witness.successors.length,4);
  replay(four,r.witness);
});
test('strict resource and fragment boundaries abstain',()=>{
  assert.equal(modal.solve(four,{maxAtoms:2}).status,'limit');
  assert.equal(modal.solve('(all A S (sub (int A) (int (int A))))',{maxRules:0}).status,'limit');
  for(const f of [truth,'(ex A S (open A))','(all A S (not (open A)))',
    '(all A S (all B S (or (open A) (closed B))))']){
    assert.equal(modal.solve(f).status,'unsupported');
    assert.equal(lean.emit(f),null);
  }
  assert.throws(()=>modal.solve(four,{maxAtoms:99}));
  assert.throws(()=>lean.emit('(all A S (open B))'));
  assert.throws(()=>lean.emit(four,'0'));
});
test('a missing declaration or an unexpected axiom cannot authorize a verdict',()=>{
  for(const text of ['','not checked',"'Case2.result2' depends on axioms: [a]",
    "'Case0.result0' depends on axioms: [sorryAx]","'Case0.result0' depends on axioms: [propext, custom]"])
    assert.equal(audit(text,0),null);
  assert.deepEqual(audit("'Case0.result0' depends on axioms: [propext, Quot.sound]",0),['propext','Quot.sound']);
});
test('nested global assumptions require both conjuncts',()=>{
  const law='(all A S (all B S (all C S (imp (and (sub A B) (sub B C)) (sub (cl A) (cl C))))))';
  assert.equal(modal.solve(law).status,'proof');
  for(const h of ['(sub A B)','(sub B C)']){
    const f=law.replace('(and (sub A B) (sub B C))',h);
    replay(f,modal.solve(f).witness);
  }
});
test('generated conditional laws agree with independent evaluation on the small catalogue',()=>{
  let state=5743;
  const pick=a=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return a[state%a.length]};
  function term(n){
    if(n===0)return pick(['A','B','C']);
    const op=pick(['neg','int','cl','meet','join']);
    return [op,term(n-1),...(['meet','join'].includes(op)?[term(n-1)]:[])];
  }
  function atom(){
    const op=pick(['open','closed','same','sub','disj']);
    return [op,term(2),...(['open','closed'].includes(op)?[]:[term(2)])];
  }
  const tally={proof:0,model:0};
  for(let i=0;i<320;i++){
    let t=i%3===0?['imp',atom(),atom()]:atom();
    for(const v of ['C','B','A'])t=['all',v,pick(['S','O','C']),t];
    const f=e.print(t),r=modal.solve(f);
    if(r.status==='limit')continue;
    assert.ok(Object.hasOwn(tally,r.status));
    tally[r.status]++;
    if(r.status==='model'&&r.witness.masks.length<=4)replay(f,r.witness);
    if(r.status==='proof')for(const m of e.models.filter(m=>m.X.length<=2))
      assert.equal(e.decide(t,m,{left:3000000}),true,f);
  }
  assert.ok(tally.proof>10&&tally.model>10);
  console.log('Generated differential checks',tally);
});
