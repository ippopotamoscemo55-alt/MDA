'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const {campaign,certify}=require('./autopilot');
const engine=require('../studio/engine')(require('../studio/spaces.json'));
const checker=require('../studio/checker')(engine);
const network=require('./network');
const corpus=require('../studio/corpus.json');

test('an expansion has a replayable parent, a typed move and a novel key',()=>{
  const r=campaign({root:'T1'});
  assert.equal(r.history.length,3);
  assert.ok(r.nodes.some(n=>n.depth>=2));
  assert.equal(new Set(r.history.map(h=>h.selected.id)).size,3);
  const keys=new Set();
  for(const n of r.nodes){
    const key=engine.key(engine.validate(engine.parse(n.formula)));
    assert.ok(!keys.has(key));keys.add(key);
    if(n.id===0)continue;
    const step=r.history.find(h=>h.selected.id===n.parent);
    assert.ok(step.moves.some(m=>m.fresh&&m.to===n.id&&m.formula===n.formula&&m.change.path));
    assert.equal(n.depth,r.nodes[n.parent].depth+1);
  }
  assert.equal(new Set(r.graph.queries.map(String)).size,r.graph.queries.length);
  assert.deepEqual(r.graph.queries,r.history.flatMap(h=>h.steps.map(s=>[s.a,s.b])));
});
test('all finite refutations replay on the actual endpoints, even unasked edges',()=>{
  const {graph:g}=campaign({root:'DISC'});
  let indirect=0;
  g.matrix.forEach((row,i)=>row.forEach((v,j)=>{
    if(v.status!=='refuted')return;
    if(!g.queries.some(([a,b])=>a===i&&b===j))indirect++;
    assert.equal(checker.check(g.formulas[i],g.formulas[j],g.models[v.model].world.witness).status,'confirmed');
  }));
  assert.ok(indirect>0);
});
test('a finite coincidence cannot settle the infinite T1 vs discrete gap',()=>{
  const r=campaign({root:'T1',cycles:1,questions:10});
  const i=r.nodes.findIndex(n=>n.formula==='(all x X (open (sing x)))');
  assert.ok(i>0);
  assert.equal(r.nodes[i].bits,r.nodes[0].bits);
  assert.equal(r.graph.matrix[0][i].status,'open');
  assert.equal(r.graph.matrix[i][0].status,'open');
});
test('zero, partial and exhausted budgets preserve unknowns',()=>{
  const z=campaign({root:'T1',budget:0});
  assert.equal(z.reason,'budget');assert.equal(z.history.length,0);
  const p=campaign({root:'CONN',budget:1});
  assert.equal(p.summary.logicalNodes,1);
  assert.equal(p.history.length,1);
  assert.equal(p.summary.work.computed,1);
  assert.ok(p.summary.open);
  assert.deepEqual(certify({root:'DISC',budget:0},1).direct,[]);
});
test('prefix replay is deterministic and rejects foreign or altered checkpoints',()=>{
  const config={root:'CL_ID'};
  const complete=campaign(config);
  for(const until of [0,1,2,3]){
    const {checkpoint}=JSON.parse(JSON.stringify(campaign(config,{until})));
    assert.deepEqual(campaign(config,{checkpoint}),complete);
    assert.throws(()=>campaign({...config,size:2},{checkpoint}),/riproducibile/);
    assert.throws(()=>campaign(config,{checkpoint:{...checkpoint,digest:'fake'}}),/riproducibile/);
  }
});
test('a caller cannot inject queries, labels, invalid bounds or code',()=>{
  for(const c of [{root:'missing'},{source:'(open A)'},{source:'(all x X (open x))'},
      {root:'T1',queries:[]},{root:'T1',source:'x'},{root:'T1',budget:-1},
      {root:'T1',cycles:100},{root:'T1',reuse:'false'},{root:'T1',matrix:[]}])
    assert.throws(()=>campaign(c));
  assert.throws(()=>certify({root:'DISC'},0));
});
test('cached decisions are isolated from edits and different model bounds',()=>{
  const s=network.session();
  const c={formulas:['(all x X (eq x x))','(all A S (open A))'],
    queries:[[0,1]],size:1,budget:1,exact:false};
  const r=s.build(c);
  assert.equal(r.matrix[0][1].status,'open');
  r.campaign.nodes[0].status='proved';
  assert.equal(s.build(c).matrix[0][1].status,'open');
  assert.equal(s.build({...c,size:2}).matrix[0][1].status,'refuted');
  assert.deepEqual([s.stats().hits,s.stats().computed],[1,2]);
});
test('all corpus roots: identical traces and evidence with and without memory',()=>{
  let saved=0;
  for(const {id:root} of corpus){
    const a=campaign({root}), b=campaign({root,reuse:false});
    assert.deepEqual(a.history,b.history,root);
    assert.deepEqual(a.graph,b.graph,root);
    assert.ok(a.summary.work.computed<=b.summary.work.computed);
    saved+=b.summary.work.computed-a.summary.work.computed;
  }
  assert.ok(saved>0);
  console.log(corpus.length,'roots,',saved,'repeated subproblem solves avoided');
});
test('transport preserves binder structure and never assumes an inhabited carrier',()=>{
  const {generate}=require('./discover');
  const get=(a,b)=>generate(a,b)?.proof?.method;
  assert.equal(get('(all A S (open A))','(all A O (open A))'),'binder');
  assert.equal(get('(all A O (open A))','(ex A S (open A))'),'binder');
  assert.equal(get('(ex A C (open A))','(ex A S (open A))'),'binder');
  assert.notEqual(get('(all x X (eq x x))','(ex x X (eq x x))'),'binder');
  assert.notEqual(get('(all A O (open A))','(all A S (open A))'),'binder');
  assert.notEqual(get('(all A S (open A))','(all A C (closed A))'),'binder');
  assert.notEqual(get('(ex A S (open A))','(ex A C (open A))'),'binder');
});
test('adaptive runs require independent formal limits and reject external verdicts',()=>{
  const {adaptive}=require('./autopilot');
  for(const limit of [undefined,0,81,1.5])assert.throws(()=>adaptive([{root:'T1'}],limit));
  assert.throws(()=>adaptive([],1));
  assert.throws(()=>adaptive([{root:'DISC',formal:{results:[]}}],1));
});
test('cofinite search abstains on reverse directions and unrecognised atoms',()=>{
  const cofinite=require('./cofinite_proof');
  const a=engine.parse('(all x X (closed (sing x)))'),b=engine.parse('(all x X (open (sing x)))');
  assert.equal(cofinite(a,b,0).witness.kind,'cofinite-N');
  assert.equal(cofinite(b,a,0),null);
  assert.equal(cofinite(a,a,0),null);
  assert.equal(cofinite(a,engine.parse('(all x X (open (int (sing x))))'),0),null);
});
