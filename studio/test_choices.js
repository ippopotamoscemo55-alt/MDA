'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const engine=require('./engine')(require('./spaces.json'));
const lab=require('./research')(engine,require('./checker')(engine));

test('Recommendations keep distinct complete profiles with corroborated evidence',()=>{
 const row=(id,bits,depth=1)=>({id,bits,depth,forward:{witness:{}},evidence:{forward:{status:'confirmed'}}});
 const rows=[row(0,'111'),row(1,'111'),row(2,'1?0'),row(3,'000'),row(4,'100',2),
  row(5,'100'),{...row(6,'011'),conflict:true},{...row(7,'011'),evidence:{}},row(8,'010')];
 assert.deepEqual(lab.recommend(rows).map(r=>r.id),[5,8,3]);
 rows[0].bits='???';
 assert.deepEqual(lab.recommend(rows),[])
});
test('Minimum covers agree with exhaustive pointwise search on all family models',()=>{
 let n=0;
 for(const m of engine.models.filter(m=>m.F)){
  const members=g=>m.S.filter(a=>Math.floor(g/2**a)%2);
  const covers=sets=>m.X.every(i=>sets.some(a=>Math.floor(a/2**i)%2));
  for(const f of m.F){
   n++;
   const chosen=members(f),best=engine.minimumCover(m,f);
   if(!covers(chosen)){assert.equal(best,null);continue}
   assert.notEqual(best,null);
   const kept=members(best);
   assert.ok(covers(kept)&&kept.every(a=>chosen.includes(a)));
   const subsets=chosen.reduce((acc,a)=>acc.concat(acc.map(s=>s.concat(a))),[[]]);
   assert.equal(kept.length,Math.min(...subsets.filter(covers).map(s=>s.length)))
  }
 }
 console.log(n,'families checked')
});
