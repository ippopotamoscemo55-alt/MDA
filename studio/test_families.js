'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const e=require('./engine')(require('./spaces.json'));
const checker=require('./checker')(e),corpus=require('./corpus.json').filter(v=>v.area==='Famiglie');
const formula=s=>e.validate(e.parse(s));
test('Families exclude ill-typed and unbound terms',()=>{
 for(const bad of ['(all B F (open B))','(all A S (@member A A))','(all x X (open (@union x)))','(all A S (@member A B))','(all B F (all B S (open B)))'])
  assert.throws(()=>formula(bad));
});
test('Empty family, empty carrier and dependent witnesses',()=>{
 const empty=e.models.find(m=>m.X.length===0);
 assert.deepEqual(empty.F,[0,1]);
 assert.deepEqual(empty.unions,[0,0]);
 const d=s=>e.decide(formula(s),empty,{left:1000});
 assert.equal(d('(all x X (not (eq x x)))'),true);
 assert.equal(d('(ex x X (eq x x))'),false);
 assert.equal(d('(ex B F (all A S (not (@member A B))))'),true);
 assert.equal(d('(all B F (ex A S (@member A B)))'),false);
 const two=e.models.find(m=>m.X.length===2);
 assert.equal(e.decide(formula('(all x X (ex y X (not (eq x y))))'),two,{left:500}),true);
 assert.equal(e.decide(formula('(all x X (ex y X (not (eq x x))))'),two,{left:500}),false);
});
test('Bit masks vs independent set semantics, 4 formulas across 14 models',()=>{
 let n=0;
 for(const m of e.models.filter(m=>m.X.length<=3)){
  const value=checker.arena({n:m.X.length,opens:m.O.map(o=>m.X.filter(i=>o&(1<<i)))});
  assert.equal(m.F.length,2**(2**m.X.length));
  for(const v of corpus){
   const b=e.decide(formula(v.formula),m,{left:3000000});
   assert.equal(value(v.formula,{left:5000000}),b,v.id);
   if(v.id!=='COVER_ONE')assert.equal(b,true);
   n++;
  }
 }
 assert.equal(n,56);
});
test('Cap applies when only the goal quantifies over families',()=>{
 const events=[...e.run({source:'(all x X (eq x x))',goal:corpus[0].formula,max:1,depth:0,size:5})];
 assert.equal(events.at(-1).modelSize,3);
 assert.equal(events[0].row.total,14);
 assert.equal(events[0].row.forward.status,'bounded');
});
