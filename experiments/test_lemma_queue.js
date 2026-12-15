'use strict';
const assert = require('node:assert/strict');
const test = require('node:test');
const run = require('./lemma_queue');
const T = '(all x X (eq x x))', E = '(ex x X (eq x x))';
const D = '(all x X (open (sing x)))', C = '(all x X (closed (sing x)))';
const H = '(all U O (all V O (imp (and (ex x X (in x U)) (ex y X (in y V))) (not (disj U V)))))';
const and = (a,b)=>'(and '+a+' '+b+')', or = (a,b)=>'(or '+a+' '+b+')';
const q = (left,right)=>({left,right});
// The recurring obligation below has exactly the same premise T.
const batch = [q(T,and(T,D)),q(T,and(or(E,T),D.replaceAll('x','z'))),q(T,and(H,D))];
test('shared witness, independent parent checks and equal node budgets',()=>{
  const fast = run({questions:batch,budget:1,policy:'reuse'});
  assert.equal(fast.resolved,3);
  assert.equal(fast.trace[0].live,3);
  assert.equal(fast.nodes[fast.trace[0].node].witness.n,2);
  assert.ok(fast.roots.every(r=>r.evidence.status==='confirmed'));
  assert.equal(run({questions:batch,budget:1,policy:'fifo'}).resolved,0);
});
test('both directions, open finite coincidence and empty space',()=>{
  const r = run({questions:[q(D,C),q(C,D),q(T,E),q(E,T)],size:5,budget:4});
  assert.deepEqual(r.roots.map(x=>x.status),['open','open','refuted','open']);
  assert.equal(r.nodes[0].checked,186);
  assert.equal(r.nodes[2].witness.n,0);
});
test('disjunction and conjunction, idempotence, no premature proof',()=>{
  const a = and(C,D), b = and(D,C);
  const input = {questions:[q(or(a,b),and(C,and(D,D)))]};
  const r = run({...input,budget:3});
  assert.equal(r.nodes.length,4);
  assert.equal(r.roots[0].status,'open');
  assert.equal(run({...input,budget:4}).roots[0].status,'proved');
});
test('full search, full budget agrees for all 6 orders',()=>{
  const xs = [q(T,T),q(T,and(E,C)),q(T,and(H,C))];
  for (const a of xs) for (const b of xs) if (a!==b) {
    const questions = [a,b,xs.find(x=>x!==a&&x!==b)];
    const states = policy=>run({questions,budget:20,policy}).roots.map(r=>r.status);
    assert.deepEqual(states('fifo'),states('reuse'));
  }
  assert.equal(run({questions:xs,budget:1,policy:'fifo'}).roots[0].status,'proved');
});
test('zero budget, direction, invalid input',()=>{
  const r = run({questions:[q(T,D),q(D,T)],budget:0});
  assert.equal(r.nodes.length,2);
  assert.equal(r.resolved,0);
  assert.throws(()=>run({questions:[q(T,'(eq x x)')],budget:1}));
  assert.throws(()=>run({questions:[],budget:-1}));
});
test('all ordered pairs of distinct conclusions for five premises',()=>{
  const pool = [T,E,D,C,H], questions = [];
  for (const p of pool) for (const a of pool) for (const b of pool)
    if (a!==b) questions.push(q(p,and(a,b)));
  for (const budget of [5,10,25]) {
    const [fifo,reuse] = ['fifo','reuse'].map(policy=>run({questions,budget,policy}));
    console.log({budget,fifo:fifo.resolved,reuse:reuse.resolved});
    if (budget===25) {
      assert.deepEqual(fifo.roots.map(r=>r.status),reuse.roots.map(r=>r.status));
      assert.equal(reuse.nodes.length,25);
      for (const [i,question] of questions.entries())
        assert.equal(reuse.roots[i].status,run({questions:[question],budget:2}).roots[0].status);
    }
  }
});
