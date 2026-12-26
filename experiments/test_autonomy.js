'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const search=require('./law_search'),{explore}=require('./autonomy');
const concepts=require('./concepts'),order=require('./concept_order');
const {solve}=require('./modal');
test('the grammar, not a list of theorems, determines the experiment',()=>{
  for(const config of [{laws:['P']},{arity:4},{budget:0},{cycles:0},{operators:['meet','x']},
    {operators:['int']},{depth:99},{operators:['meet','meet']},{batch:'h'}])
    assert.throws(()=>explore(config));
  const input={operators:['cl','join','meet'],cycles:2};
  const r=explore(input);
  assert.ok(r.history.length>0);
  assert.ok(r.evidence.every(v=>!v.right.includes('(int ')));
  assert.deepEqual(r,explore(input));
  assert.equal(explore({budget:1}).evidence.length,1);
});
test('new restrictions follow failed parents and every bridge points back to two earlier laws',()=>{
  const r=explore({cycles:6,budget:90});
  assert.ok(r.bridges.length>0);
  for(const h of r.history)for(const q of h.questions){
    assert.equal(q.parents.length,search.parents(q.domains).length);
    for(const id of q.parents){
      assert.ok(id<q.id);
      assert.equal(r.evidence[id].status,'candidate-countermodel');
    }
  }
  for(const b of r.bridges)for(const id of b.via)assert.ok(id<b.id);
  assert.ok(r.evidence.every(v=>!v.status.startsWith('lean-')));
});
test('three independent variables, with a synthesized converse using two arguments',()=>{
  const r=explore({arity:3,cycles:2,budget:64});
  assert.ok(r.laws.some(l=>l.plan.args.length===2));
  for(const l of r.laws)assert.equal(solve(l.plan.converse).status,'proof');
});
test('independent generated properties have proofs proposed in both directions',()=>{
  const s=concepts.synthesize({cycles:10,budget:40});
  assert.ok(s.plans.some(p=>p.plan.args.length===2));
  for(const {plan} of s.plans){
    assert.equal(solve(plan.forward).status,'proof');
    assert.equal(solve(plan.converse).status,'proof');
  }
  const g=order.explore(s);
  for(const x of g.questions)assert.ok(g.questions.some(y=>y.i===x.j&&y.j===x.i));
});
