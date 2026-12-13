'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const engine=require('./engine.js')(require('./spaces.json'));
const base={source:'(all A S (same (Orbita A) A))',grammar:'gen Orbita S = (cl (Orbita $a)) | (neg (Orbita $a))',depth:3,max:100,size:4};
function run(over={}){
 const messages=[...engine.run({...base,...over})];
 const result=messages.pop();
 return {result,rows:messages.map(x=>x.row)};
}
test('Recursive grammar: all depths and a concrete finite countermodel',()=>{
 const {result,rows}=run();
 assert.equal(rows.length,15);
 assert.equal(rows[14].parent,6);
 assert.equal(rows[14].back.witness.n,1);
 assert.deepEqual(rows[14].back.witness.opens,[[],[0]]);
 assert.equal(rows[0].count,47);
 assert.equal(rows[6].bits,rows[0].bits);
 assert.equal(result.cut,false);
 assert.equal(run({depth:10,max:12}).result.cut,true)
});
test('Mutual recursion terminates and uses inner productions',()=>{
 const r=run({grammar:'gen Orbita S = (cl (B $a))\ngen B S = (int (Orbita $a))'});
 assert.equal(r.rows[2].formula,'(all A S (same (cl (int A)) A))');
 assert.equal(run({grammar:'gen Orbita S = (Orbita $a)'}).rows.length,1);
 assert.equal(run({grammar:'gen Orbita S = (neg (Orbita $a))',rules:'doppio: (neg (neg $a)) => $a'}).result.edges.some(e=>e[1]===0),true)
});
test('Custom logical symbols and idiomatic equivalence',()=>{
 const r=run({grammar:'gen P B = (not (P $a))',source:'(all A S (P (closed A)))'});
 assert.equal(r.rows[0].bits,r.rows[2].bits);
 assert.equal(r.rows[1].count,0);
 const d=run({source:'(all A S (same (cl A) (neg (int (neg A)))))',size:5});
 assert.equal(d.rows[0].count,186)
});
test('Only typed, closed input and bounded jobs',()=>{
 for(const bad of [{goal:'(in x A)'},{source:'(all x X (in x x))'},{source:'(all x X (ex x O (open x)))'},
  {source:'(all x X (sing x))'},{grammar:'gen Orbita S = (open $a)'},{grammar:'gen Orbita S = (xyz $a)'},
  {rules:'oops: (cl $a) => (int $b)'},{max:251},{size:6},{depth:11},{source:'(eval foo)'}])
  assert.throws(()=>run(bad));
});
test('An exhausted computation never reports a bounded success',()=>{
 const src='(all A S (all B S (all C S (all D S (all E S (all F S (all G S (same A A))))))))';
 const r=run({source:src,goal:'(all U O (open U))',depth:0,size:5});
 assert.ok(r.rows[0].bits.includes('?'));
 assert.equal(r.rows[0].back.status,'unknown')
});
test('Rewrites in both directions, redundant paths and skipped type errors',()=>{
 const r=run({source:'(all U O (all V O (disj U V)))',rules:'sym: (disj $a $b) => (disj $b $a)\ninvalid: (disj $a $b) => (cl $a)'});
 assert.equal(r.rows.length,2);
 assert.equal(r.result.skipped,2);
 assert.equal(r.result.edges.length,2)
});
test('Quantifiers, witness direction, domain extensions',()=>{
 const r=run({source:'(all x X (ex U O (in x U)))',swap:true,domains:true,flip:true,depth:1});
 assert.equal(r.rows.length,6);
 assert.equal(r.rows[0].count,47);
 assert.ok(r.rows.some(r=>r.back.status==='refuted'))
});
