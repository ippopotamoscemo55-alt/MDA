'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const engine=require('./engine.js')(require('./spaces.json'));
const checker=require('./checker.js')(engine);
const lab=require('./research.js')(engine,checker);
const arch=require('./examples/campagna-T1.json');
test('Renaming preserves binding, swapping variables changes it',()=>{
 const key=(a,b,c)=>lab.canonical('(all '+a+' X (ex '+b+' X (eq '+a+' '+c+')))');
 assert.equal(key('x','y','y'),key('a','b','b'));
 assert.notEqual(key('x','y','x'),key('a','b','b'));
});
test('Replay reference, cross-check both directions and generate followups',()=>{
 let count=0,witnesses=0,proposals=0;
 for(const job of arch.runs){
  const events=[...lab.run(job.config)];
  const end=events.pop();
  proposals+=end.suggestions.length;
  assert.equal(events.length,job.rows.length);
  events.forEach(({row},i)=>{
   assert.equal(row.formula,job.rows[i].formula);
   assert.equal(row.conflict,false);
   for(const direction of ['forward','back']){
    if(row[direction].witness){
     assert.equal(row.evidence[direction].status,'confirmed');
     witnesses++;
    }
   }
   count++;
  });
 }
 assert.ok(proposals>0);
 assert.deepEqual([count,witnesses],[166,66]);
});
test('Invalid models, disagreement and tautology are distinct',()=>{
 const p='(all x X (eq x x))',q='(not '+p+')';
 assert.equal(checker.check(p,q,{n:1,opens:[[]]}).status,'unchecked');
 assert.equal(checker.check(q,p,{n:1,opens:[[],[0]]}).status,'disagreement');
 assert.ok(checker.propositional('(and '+p+' '+q+')',p));
 assert.ok(!checker.propositional(p,q));
});
