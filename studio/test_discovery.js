'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const engine=require('./engine')(require('./spaces.json'));
const lab=require('./research')(engine,require('./checker')(engine));
const archive=require('./examples/rete-92.json');
test('92 ricerche, due verificatori, archivio senza verdetti precalcolati',()=>{
 let rows=0,witnesses=0;
 const formulas=new Map();
 for(const job of archive.runs){
  assert.equal(job.rows,undefined);
  for(const {row} of lab.run(job.config)){
   if(!row)continue;
   rows++;
   assert.equal(row.conflict,false);
   for(const d of ['forward','back'])if(row[d].witness){
    assert.equal(row.evidence[d].status,'confirmed');
    witnesses++;
   }
   if(!row.depth)formulas.set(job.config.anchor,row.formula);
  }
 }
 assert.deepEqual([rows,witnesses],[1752,875]);
 // Construct the relation table before comparing it to known controls.
 const profiles=new Map();
 for(const [id,f] of formulas){
  const tree=engine.validate(engine.parse(f));
  profiles.set(id,engine.models.filter(m=>m.X.length<=4).map(m=>engine.decide(tree,m,{left:3000000})));
 }
 const implications=new Map();
 for(const [a,x] of profiles)for(const [b,y] of profiles)
  implications.set(a+'→'+b,x.every((v,i)=>!v||y[i]));
 assert.equal(implications.get('T2→T1'),true);
 assert.equal(implications.get('T1→T0'),true);
 assert.equal(implications.get('T0→T1'),false);
 // Finite-only coincidence, never promote to general theorem.
 assert.equal(implications.get('T1→T2'),true);
});
