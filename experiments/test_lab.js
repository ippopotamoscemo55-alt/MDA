'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {readConfig}=require('./lab');
const {job}=require('./desktop');
const {pathProof}=require('./modal_lean');
const order=require('./concept_order');
const {explore}=require('./autonomy');
test('the browser contributes only settings, never scripts or verdicts',()=>{
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-grammar-'));
  try{
    const p=path.join(dir,'browser.json');
    const r=explore({cycles:1});
    r.evidence=[{right:'junk',status:'lean-verified'}];r.source='junk';
    fs.writeFileSync(p,JSON.stringify([r]));
    assert.deepEqual(readConfig(p),r.config);
    r.config.axiom='junk';
    fs.writeFileSync(p,JSON.stringify([r]));
    assert.throws(()=>readConfig(p));
  }finally{fs.rmSync(dir,{recursive:true,force:true})}
});
test('desktop accepts a bounded grammar or a known preset only',()=>{
  for(const x of ['constructor','__proto__','junk',{source:'bad'},{operators:['meet'],file:'x'},
    {operators:['meet'],depth:4},{operators:['cl','join'],cycles:13}])assert.throws(()=>job(x));
  assert.equal(job('three').config.arity,3);
  assert.deepEqual(job({operators:['int','meet']}).config.operators,['int','meet']);
});
test('transitive closure exposes no self-loop and checks every intermediate formula',()=>{
  const g={vertices:[0,1,2],links:[{i:0,j:1,proof:0},{i:1,j:2,proof:1},{i:2,j:1,proof:2}],
    formal:{results:[0,1,2].map(()=>({status:'lean-verified'}))}};
  assert.deepEqual(order.paths(g),[{i:0,j:2,path:[0,1]}]);
  g.formal.results[1].status='unverified';
  assert.throws(()=>order.paths(g));
  const a='(all A S (imp (open A) (sub A (int A))))';
  const b='(all A S (imp (sub A (int A)) (sub A (int (cl A)))))';
  assert.equal(pathProof([a,b]).right,'(all A S (imp (open A) (sub A (int (cl A)))))');
  assert.throws(()=>pathProof([b,a]));
});
