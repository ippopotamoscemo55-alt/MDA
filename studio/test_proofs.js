'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const engine=require('./engine')(require('./spaces.json'));
const lean=require('./certificate')(engine,null);
const corpus=require('./corpus.json'),gap=require('./gap')(engine,{corpus});
const A='(all A S (open A))',B='(all A S (closed A))';
test('Reach across a non-parent edge without trusting labels, directions or signatures',()=>{
 const rows=[A,'(or '+A+' '+B+')','(ex A S (closed A))','(not (not (or '+A+' '+B+')))'].map(
  (formula,i)=>({formula,parent:i===0?null:i===3?2:0,bits:'111',transformation:{effect:'strengthen'}}));
 assert.equal(lean.routes(rows)[3].forward,undefined);
 const routes=lean.routes(rows,[[3,1],[1,3],[2,2],[9,0]]);
 assert.deepEqual(routes[3].forward,[0,1,3]);assert.equal(routes[3].back,undefined);
 assert.ok(lean.pathProof(routes[3].forward.map(i=>rows[i].formula)));
 assert.equal(routes[2].forward,undefined)
});
test('Check both directions independently and stop at unknown or nonmonotone contexts',()=>{
 const r=lean.routes([{formula:A},{formula:'(not (not '+A+'))',parent:0}])[1];
 assert.deepEqual(r.forward,[0,1]);assert.deepEqual(r.back,[1,0]);
 for(const pair of [
  ['(all x X (eq x x))','(ex x X (eq x x))'],
  [A,'(all A S (open (cl A)))'],
  ['(all A S (iff (open A) (and (open A) (closed A))))','(all A S (iff (open A) (or (open A) (closed A))))'],
  ['(all A S (sub A A))','(all A S (sub (cl A) A))'],
  ['(all A O (open A))','(all A C (open A))']
 ])assert.equal(lean.pathProof(pair),null);
 assert.equal(lean.pathProof(Array(12).fill(A)),null);
 assert.throws(()=>lean.pathProof([A,'(open A)']))
});
test('A finite-only obstruction requires an exact recognized formula',()=>{
 const t2=corpus.find(c=>c.id==='T2').formula;
 assert.equal(gap.match(A).proof,'discGap');
 assert.equal(gap.match('(or '+t2+' (and '+A+' (all x X (open (sing x)))))').proof,'(either t2Gap (both discGap pointsGap))');
 for(const source of ['(all A O (open A))',gap.premise,'(or '+A+' '+gap.premise+')','(ex A S (open A))'])assert.equal(gap.match(source),null)
});
test('Every directed first move in the corpus admits a reconstructed proof term',()=>{
 let n=0;
 for(const {formula:source} of corpus){
  for(const {row} of engine.run({source,max:250,size:1,depth:1,structural:true,domains:true,flip:true,swap:true})){
   const d=row?.transformation?.effect;
   if(!d||d==='unknown')continue;
   const pair=[source,row.formula];if(d==='strengthen')pair.reverse();
   assert.ok(lean.pathProof(pair),JSON.stringify(pair));n++
  }
 }
 assert.ok(n>100);console.log(n+' proposed proofs from actual moves')
});
test('The finite/infinite example finds four distinct formulas without changing finite verdicts',()=>{
 const {config}=require('./examples/finito-infinito.json');
 assert.equal(config.goal,gap.premise);
 const rows=[...engine.run(config)].filter(x=>x.row).map(x=>x.row);
 const hits=rows.filter(r=>gap.match(r.formula));
 assert.deepEqual(hits.map(r=>gap.match(r.formula).proof).sort(),['allClosedGap','closedGap','discGap','openGap']);
 for(const r of hits)assert.equal(r.back.status,'bounded')
});
test('Alpha equivalence preserves binding, domains, operand order and family references',()=>{
 const a='(all x X (ex y X (eq x y)))',b='(all y X (ex x X (eq y x)))';
 assert.equal(lean.pathProof([a,b]).equivalent,true);
 assert.match(lean.pathProof([a,b]).body,/satisfies s node0 ↔ satisfies s node1/);
 for(const wrong of ['(all y X (ex x X (eq x y)))','(all y X (ex x X (eq x x)))']){
  assert.equal(lean.pathProof([a,wrong]),null)
 }
 assert.equal(lean.pathProof([A,'(all A O (open A))']).equivalent,false);
 assert.equal(lean.pathProof(['(all F F (open (@union F)))','(all B F (open (@union B)))']).equivalent,true);
 assert.equal(gap.match('(all x S (open x))').reference,A);
 assert.equal(gap.match('(and (all x S (open x)) (all x X (open (sing x))))').proof,'(both discGap pointsGap)');
 assert.equal(gap.match('(all x O (open x))'),null);
 assert.throws(()=>lean.pathProof([a,'(all z X (ex z X (eq z z)))']));
});
test('Two distinct points are essential to force infinitude in hyperconnected T1 spaces',()=>{
 const {config}=require('./examples/iperconnesso.json');
 const hit=gap.match(config.source);
 assert.equal(hit.proof,'splitGap');
 const [first,summary]=engine.run(config);
 assert.equal(first.row.back.status,'bounded');
 assert.equal(summary.models,first.row.total);
 const unguarded=engine.print(engine.parse(config.source)[2]);
 assert.equal(gap.match(unguarded),null);
 const [bad]=engine.run({...config,source:unguarded});
 assert.equal(bad.row.back.status,'refuted');
 assert.ok(bad.row.back.witness.n<2)
});
test('On-demand bundle shares edges, derives equivalence and refuses unsupported implications',()=>{
 const b='(all Z S (open Z))',c='(all W S (open W))';
 const pack=lean.batch([[A,b],[A,b,c],[A,b,c],[c,A]]);
 assert.equal(pack.edges,3);assert.equal(pack.nodes,3);assert.equal(pack.targets,3);
 assert.equal(pack.body.match(/theorem edge0_1 /g).length,1);
 assert.match(pack.body,/theorem equivalent0_2/);
 assert.equal(lean.batch([[A,b],[gap.premise,A]]),null);
 assert.equal(lean.batch([]),null)
});
