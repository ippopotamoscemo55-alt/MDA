'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const {tasks,learn,guard,classify,quotient,rejected,subsets}=require('./abduction');
const {solve}=require('./modal');
const {job}=require('./desktop');
const qs=tasks();
test('search on repeated variables yields distinct questions and nontrivial cuts',()=>{
  assert.equal(qs.length,60);
  assert.equal(new Set(qs.map(q=>guard(q.t,[]))).size,60);
  assert.equal(new Set(qs.map(q=>q.group)).size,7);
  assert.deepEqual([...subsets(3,2)],[[0,1],[0,2],[1,2]]);
  let limits=0,plans=0;
  for(const q of qs){
    const it=learn(q);
    assert.ok(it.skipped>0);
    for(const s of it.trace){
      if(!s.cut)continue;
      const w=solve(s.forward).witness;
      assert.deepEqual(rejected(q.pool,w),s.cut);
      assert.ok(s.ids.every(i=>!s.cut.includes(i)));
    }
    if(it.plan){
      plans++;
      assert.ok(it.plan.ids.length>=2);
      assert.ok(it.plan.drops.every(t=>solve(t).status==='model'));
    }else{
      limits++;
      const w=solve(it.trace.at(-1).forward).witness;
      const {p,small}=quotient(q.t,w);
      assert.equal(p.length,4);assert.equal(small.successors.length,2);
      for(const [x,y] of p.entries()){
        assert.equal(w.valuations[x]&1,small.valuations[y]);
        assert.deepEqual(new Set(w.successors[x].map(i=>p[i])),new Set(small.successors[y]));
      }
    }
  }
  assert.equal(plans,58);assert.equal(limits,2);
});
test('limits, changed targets and unproved deletions cannot close a question',()=>{
  const item={...learn(qs[0]),positive:0},p=item.plan;
  const data={laws:{results:[{right:p.claim,status:'limit'}]},evidence:{results:[]}};
  assert.equal(classify(data,item),'open');
  data.laws.results[0].status='lean-verified';
  assert.equal(classify(data,item),'equivalence');
  data.evidence.results=p.drops.map(right=>({right,status:'lean-refuted'}));
  assert.equal(classify(data,item),'irredundant');
  data.laws.results[0].right='different';
  assert.equal(classify(data,item),'open');
  const neg={...learn(qs[2]),negative:0};
  data.limits={results:[{right:guard(neg.t,[]),status:'lean-refuted'}]};
  assert.equal(classify(data,neg),'open');
});
test('web presets have fixed limits',()=>{
  assert.deepEqual(job('project'),{projection:true});
  assert.equal(job('projectAll').extended,true);
  assert.throws(()=>job({projection:true,limit:999}));
});
test('a second strategy must retry precisely the unsolved claims',()=>{
  const {retry}=require('./abduction'),{synthesis,retrySynthesis}=require('./modal_lean');
  const ps=qs.slice(0,2).map(q=>learn(q).plan);
  const laws={results:[{right:ps[0].claim,status:'lean-verified'},{right:ps[1].claim,status:'unverified'}],
    stats:{batches:1},sources:{},dependencies:{},version:'v'};
  const run={retrySynthesis(xs){
    assert.deepEqual(xs,[ps[1]]);
    const a=synthesis(xs[0]),b=retrySynthesis(xs[0]);
    assert.equal(a.right,b.right);assert.notEqual(a.source,b.source);
    return {...laws,results:[{right:b.right,status:'lean-verified'}]};
  }};
  retry(run,laws,ps,()=>{});
  assert.equal(laws.results[1].status,'lean-verified');assert.equal(laws.stats.retries,1);
});
