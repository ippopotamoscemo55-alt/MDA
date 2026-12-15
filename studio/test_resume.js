'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const engine=require('./engine')(require('./spaces.json'));
const lab=require('./research')(engine,require('./checker')(engine));
const archive=require('./examples/campagna-T1.json');
const family=require('./corpus.json').find(v=>v.id==='OPEN_UNION');
const copy=x=>JSON.parse(JSON.stringify(x));
function resumeTest(config){
 const baseline=[...lab.run(config)];
 const segments=[];
 let state=null,pauses=0;
 for(;;){
  const first=lab.run(config,state,3);
  let interrupted=false;
  for(const event of first){
   if(event.checkpoint){
    const {checkpoint,...row}=event;
    segments.push(row);state=copy(checkpoint);interrupted=true;pauses++;
    assert.equal(state.cursor.next,segments.length);
    assert.throws(()=>[...lab.run({...config,size:1},state)],/incompatibile/);
    break
   }
   segments.push(event);
  }
  if(!interrupted)break;
 }
 assert.deepEqual(segments,baseline);
 return pauses
}
test('Resume every reference search with the same rows, witnesses, moves, edges and budgets',()=>{
 let n=0;
 for(const {config} of archive.runs)n+=resumeTest(config);
 assert.ok(n>20);console.log(n+' checkpoints for 19 historical searches')
});
test('Resume with canonical reduction, pairs and family domain',()=>{
 const config={source:family.formula,goal:'(all x X (closed (sing x)))',depth:2,size:3,max:17,
   structural:true,flip:true,reduction:'canonical-v1',pairs:true};
 assert.ok(resumeTest(config)>2);
});
test('An interrupted recursive grammar preserves abstract patterns',()=>{
 assert.ok(resumeTest({source:'(all A S (same (Orbit A) A))',grammar:'gen Orbit S = (cl (Orbit $a)) | (neg (Orbit $a))',depth:4,max:50,size:3})>1);
});
test('Round-robin search resumes mid-level and preserves parent provenance',()=>{
 const c={source:'(all x X (closed (sing x)))',depth:3,size:3,max:30,
  strategy:'profiles-v1',structural:true,domains:true,flip:true,reduction:'canonical-v1'};
 assert.ok(resumeTest(c)>2);
 const rows=[...lab.run(c)].filter(e=>e.row).map(e=>e.row);
 for(const r of rows.slice(1)){
  assert.ok(r.parent<r.id);
  assert.equal(rows[r.parent].depth+1,r.depth)
 }
});
test('Reject damaged saved syntax and invalid parents before evaluating any queued node',()=>{
 const c={source:'(all x X (not (eq x x)))',depth:2,size:2,max:12,structural:true,flip:true};
 const state=lab.run(c,null,1).next().value.checkpoint;
 for(const edit of [
  s=>{s.cursor.queue[1].tree=[['not'],engine.parse(c.source)]},
  s=>{s.cursor.queue[1].tree=['not',['eq','free','free']]},
  s=>{s.cursor.queue[1].parent=1},
  s=>{s.cursor.queue[1].path='0.1'},
  s=>{s.cursor.next='1'},
  s=>{s.cursor.queue[0].tree=engine.parse('(ex x X (eq x x))')},
  s=>{s.rows[0].pattern='wrong'},
  s=>{delete s.cursor.queue}
 ]){
  const bad=copy(state);edit(bad);
  assert.throws(()=>lab.run(c,bad).next(),/Ripresa incompatibile/);
 }
 assert.deepEqual([...lab.run(c,copy(state))],[...lab.run(c)].slice(1));
});
test('Ordered catalogue, target, profiles, verdicts and witnesses survive a checkpoint',()=>{
 const c={source:'(all x X (closed (sing x)))',goal:'(all x X (eq x x))',size:3,max:12,depth:2,flip:true,structural:true};
 const state=lab.run(c,null,1).next().value.checkpoint;
 assert.equal(state.rows[0].back.status,'refuted');
 const baseline=[...lab.run(c)].slice(1);
 const old=copy(state);delete old.modelOrder;
 assert.deepEqual([...lab.run(c,old)],baseline);
 for(const edit of [
  s=>s.modelOrder.reverse(),s=>{s.cursor.target=s.cursor.target.slice(1)},
  s=>{s.cursor.target='0'.repeat(s.cursor.target.length)},
  s=>{s.rows[0].bits='?1'+s.rows[0].bits.slice(2)},
  s=>{s.rows[0].bits=s.rows[0].bits.slice(1)},
  s=>{s.rows[0].forward.status='unknown'},s=>{s.rows[0].back.witness.n=123},
  s=>{s.rows[0].count++},s=>{s.rows[0].formula=c.goal},s=>{s.cursor.signatures=[]},
  s=>{delete s.modelOrder;s.rows[0].bits=s.cursor.target}
 ]){
  const bad=copy(state);edit(bad);
  assert.throws(()=>lab.run(c,bad).next(),/firme o modelli/)
 }
 const reversed=require('./engine')(require('./spaces.json').slice().reverse());
 const other=require('./research')(reversed,require('./checker')(reversed));
 assert.throws(()=>other.run(c,state).next(),/firme o modelli/);
 assert.deepEqual([...lab.run(c,state)],baseline)
});
