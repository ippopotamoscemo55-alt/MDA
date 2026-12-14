'use strict';
// Run the production JS evaluator and the same translator used for exported certificates.
const e=require('../engine')(require('../spaces.json'));
const lean=require('../certificate')(e,require('../checker')(e));
const corpus=require('../corpus.json');
const {spawnSync}=require('node:child_process');
const fs=require('node:fs'),path=require('node:path');
const dir=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'mda-'));
const cases=[];
for(const model of e.models.filter(m=>m.X.length<=3)){
 const w={n:model.X.length,opens:model.O.map(o=>model.X.filter(i=>o&(1<<i)))};
 const scope='Sample'+cases.length;cases.push('namespace '+scope,...lean.environment(w,true));
 cases.push('example : topology = true := by decide');
 for(const {formula,id,area} of corpus){
  if(area==='Famiglie'&&w.n>2)continue;
  const expected=e.decide(e.validate(e.parse(formula)),model,{left:3000000});
  cases.push('-- '+id,'example : '+lean.translate(formula)+' = '+expected+' := by decide');
 }
 cases.push('end MDAWitness','end '+scope);
}
function compile(code){
 const file=path.join(dir,'Suite.lean');
 fs.writeFileSync(file,code);
 const p=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:120000});
 if(p.error)throw p.error;
 return p;
}
try{
 const code=cases.join('\n');
 const good=compile(code);
 if(good.status!==0)throw Error(good.stdout+good.stderr);
 const bad=compile(code.replace(/(example : \(.* = )(true|false)( := by decide)/,(_,a,v,b)=>a+(v==='true'?'false':'true')+b));
 if(bad.status===0||!bad.stdout.includes('decide'))throw Error('Negative control failed');
 const formula='(all x X (ex y X (not (eq x y))))';
 const proof=f=>'def pts : List Nat := [0,1]\nexample : '+lean.translate(f)+' = true := by decide';
 if(compile(proof(formula)).status!==0)throw Error('Binding control failed');
 const swapped=compile(proof(formula.replace('eq x y','eq x x')));
 if(swapped.status===0||!swapped.stdout.includes('decide'))throw Error('Unexpected acceptance');
 console.log(cases.filter(x=>x.startsWith('example : (')).length+' comparisons accepted, flipped result rejected');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
