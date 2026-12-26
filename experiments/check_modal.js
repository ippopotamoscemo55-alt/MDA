'use strict';
const assert=require('node:assert/strict');
const {cases}=require('./modal_benchmark');
const {withModal}=require('./modal_verify');
const {header,emit}=require('./modal_lean');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const targets=cases().map(t=>t.formula);
const four='(all A S (all B S (sub (meet (meet (cl (meet A B)) (cl (meet A (neg B)))) (meet (cl (meet (neg A) B)) (cl (meet (neg A) (neg B))))) (meet A (neg A)))))';
const nested='(all A S (all B S (all C S (imp (and (sub A B) (sub B C)) (sub (cl A) (cl C))))))';
const c=require('./concepts').synthesize({cycles:10,budget:40});
const dual=c.plans.find(p=>p.plan.args.length===2);
const link=c.plans.findIndex((p,i)=>i>0&&p.predicate===c.plans[0].predicate);
assert.ok(dual&&link>0);
withModal(run=>{
  const batch=run([...targets,four,nested]);
  const ok=batch.results.filter(r=>r.status==='lean-verified');
  const no=batch.results.filter(r=>r.status==='lean-refuted');
  assert.equal(ok.length,53);assert.equal(no.length,33);
  assert.equal(batch.results[84].witness.masks.length,4);
  assert.equal(batch.results[85].status,'lean-verified');
  assert.equal(run([four]).stats.reused,1);
  batch.results[84].status='altered';
  assert.equal(run([four]).results[0].status,'lean-refuted');
  const proof=run.characterizations([dual.plan]).results[0];
  assert.equal(proof.status,'lean-verified',proof.diagnostic);
  assert.equal(proof.right,dual.plan.claim);
  assert.equal(run.bridges([[c.plans[0].plan,c.plans[link].plan]]).results[0].status,'lean-verified');
  console.log('Modal comparison 52 proofs and 32 refutations, plus four-point frame, assumptions, converse and bridge');
});
// Only locally generated modules and controlled mutations are compiled.
const work=fs.mkdtempSync(path.join(os.tmpdir(),'mda-invalid-'));
try{
  const compile=args=>spawnSync(process.env.LEAN||'lean',args,{cwd:work,env:{...process.env,LEAN_PATH:work},
    timeout:120000,encoding:'utf8'});
  for(const name of ['Core','Separation','Cofinite','General','Discovery','Modal','Filtration','FiniteLaw']){
    fs.copyFileSync(path.resolve(__dirname,'../studio/lean',name+'.lean'),path.join(work,name+'.lean'));
    const p=compile(['-o',name+'.olean',name+'.lean']);
    assert.equal(p.status,0,p.stdout+p.stderr);
    assert.ok(!p.stdout.includes('sorry'));
  }
  const law=emit(nested).source,model=emit(four).source;
  const wrong=[
    [law,law.replace('conclusion.text = "','conclusion.text = "incorrect ')],
    [law,law.replace('exact step','exact False.elim')],
    [model,model.replace('(row x).testBit y.val = true','False')],
    [model,model.replace(/def v0 .*\n/,'def v0 (_ : Fin 4) : Prop := False\n')]
  ];
  for(const [src,mutation] of wrong){
    assert.notEqual(src,mutation);
    fs.writeFileSync(path.join(work,'Reject.lean'),header+mutation);
    const p=compile(['Reject.lean']);
    assert.equal(p.status,1,p.stdout+p.stderr);
    assert.match(p.stdout,/error:/);
  }
  console.log('Four corrupted proofs rejected. Finite filtration compiled.');
}finally{fs.rmSync(work,{force:true,recursive:true})}
