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
test('repair lattice has a parent for each restricted variable',()=>{
  const {variants}=require('./repair');
  const {variables,out}=variants(require('./repair_example.json')[0]);
  assert.deepEqual(variables,['A','B']);
  assert.equal(out.length,9);
  assert.deepEqual(out.find(n=>n.key==='OC').parents,['SC','OS']);
  assert.throws(()=>variants('(all x X (eq x x))'));
});
test('network ignores external formal labels and enforces the separate budget',()=>{
  const network=require('./network');
  const c={formulas:[seeds[0].left,seeds[0].right],queries:[[0,1]],budget:0,
    formal:{results:[{status:'lean-verified'}]}};
  assert.equal(network(c).matrix[0][1].status,'open');
  assert.throws(()=>network.certify([c]),/leanBudget/);
});
test('anti-unification preserves repeated arguments and excludes a mismatch',()=>{
  const {abstract,match}=require('./abstract');
  const {training,heldOut}=require('./abstract_example.json');
  const t=abstract(training);
  assert.equal(t,'(all P0 S (same (cl (cl P0)) (cl P0)))');
  assert.deepEqual(match(t,heldOut[1]),['W']);
  assert.equal(match(t,heldOut[2]),null);
  assert.throws(()=>abstract([training[0]]));
  assert.throws(()=>abstract([training[0],'(all A O (open A))']));
});
test('anti-unification can infer two independent parameters',()=>{
  const {abstract}=require('./abstract');
  const t=abstract(['(all A S (all B S (same (meet A B) (meet B A))))',
    '(all U S (all V S (same (meet (cl U) (int V)) (meet (int V) (cl U)))))']);
  assert.equal(t,'(all P0 S (all P1 S (same (meet P0 P1) (meet P1 P0))))');
});
test('a syntactic match alone cannot discharge an open domain',()=>{
  const {propose}=require('./abstract');
  const r=propose(require('./refine_example.json'),'O');
  assert.ok(r.matches[3].matched);
  assert.ok(!r.matches[3].script);
  assert.equal(r.matches[3].missing,'(all A S (open A))');
});
test('candidate screening discards by witness only and never asserts equivalence',()=>{
  const {candidates,screen}=require('./bridge');
  const cover=require('../studio/corpus.json').find(c=>c.id==='COVER_ONE').formula;
  const r=screen(cover,candidates());
  assert.equal(new Set(candidates()).size,384);
  assert.equal(r.retained.length,8);
  assert.equal(r.rejected.length,376);
  assert.ok(r.rejected.every(x=>r.witnesses[x.index]));
  assert.equal(r.equivalent,undefined);
});
test('a portable notebook does not import proof labels or stale semantics',()=>{
  const {pack,validate}=require('./memory');
  const {training}=require('./abstract_example.json');
  const book=pack([training,training.slice().reverse()]);
  assert.equal(book.entries.length,1);
  assert.deepEqual(validate({...book,status:'lean-verified'}),book);
  assert.throws(()=>validate({...book,semantics:'old'}),/Semantica/);
  const tampered=structuredClone(book);
  tampered.entries[0].template='(all A S (open A))';
  assert.throws(()=>validate(tampered),/modificati/);
  assert.throws(()=>pack([[training[0],training[0]]]));
});
test('the 2-point quotient misses four distinctions',()=>{
  const {discover,word}=require('./operators');
  assert.deepEqual([0,1,2,3].map(n=>discover(n).words.length),[1,2,10,14]);
  const a=word(['int',['cl',['int','A']]]),b=word(['cl',['int','A']]);
  assert.notEqual(a.state,b.state);
  assert.equal(word(['neg',['int',['neg','A']]]).short,'k');
});
test('a transition system cannot silently change the free parameter',()=>{
  const {equality}=require('./operators');
  const ctx=new Map([['A',{}],['B',{}]]);
  assert.equal(equality(['same',['cl',['cl','A']],['cl','B']],ctx),null);
  assert.equal(equality(['same',['int','A'],['cl','A']],ctx),null);
});
test('larger witnesses force refinement before proof search',()=>{
  const {history}=require('./operators').refine();
  assert.deepEqual(history.map(h=>h.failures.length),[3,4,4,0]);
  assert.ok(history[2].failures.every(f=>f.n===3));
});
test('opaque logical rules keep quantified atoms distinct',()=>{
  const p='(ex x X (eq x x))',q='(all A S (open A))';
  const t=generate('(and '+p+' '+q+')',p);
  assert.equal(t.proof.method,'propositional');
  assert.equal(t.proof.cases,4);
  assert.equal(t.universal,false);
  assert.equal(generate('(or '+p+' '+q+')',p),null);
});
