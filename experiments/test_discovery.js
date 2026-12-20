'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const {generate}=require('./discover');
const {audit}=require('./verify_discovery');
const {laws,seeds,variations}=require('./check_discovery');
test('canonical source, no raw Lean, universal goal without antecedent',()=>{
  const a=generate(' (all x X (not (eq x x))) ',laws[1].right);
  assert.equal(a.universal,true);
  assert.ok(!a.source.includes('satisfies s premise →'));
  assert.ok(a.source.includes('premise.ok'));
  assert.throws(()=>generate('(all x X (eq x x))\n#eval 0',a.right));
  assert.throws(()=>generate(a.left,a.right,'0\n#eval 0'));
});
test('typed bridge survives renaming and cannot be supplied by a disjunction',()=>{
  const small='(all first X (all second X (eq first second)))';
  const a=generate(small,seeds[0].right);
  assert.equal(a.proof.bridge,'small');
  assert.equal(a.universal,false);
  assert.equal(generate('(or '+small+' '+small+')',seeds[0].right),null);
});
test('a candidate is never proof evidence',()=>{
  for(const q of [...seeds,...variations,...laws])
    assert.equal(generate(q.left,q.right).status,undefined);
  assert.equal(generate(seeds[1].left,'(all A S (open A))'),null);
});
test('missing report, sorry, unknown axioms and wrong index fail closed',()=>{
  const ok="'Case4.result4' depends on axioms: [propext, Quot.sound]";
  assert.deepEqual(audit(ok,4),['propext','Quot.sound']);
  for(const s of ['',ok+'\nsorry',ok.replace('propext','untrusted'),ok.replace('Case4','Case2')])
    assert.equal(audit(s,4),null);
});
