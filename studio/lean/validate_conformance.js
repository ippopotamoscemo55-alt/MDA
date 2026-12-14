'use strict';
// Differential test: Lean model of validate against the real engine.validate.
// #eval comparison, not a kernel proof; the negative controls use decide.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const assert=require('node:assert/strict');
const e=require('../engine')(require('../spaces.json'));
const gen=require('../certificate')(e,require('../checker')(e));
const Q=JSON.stringify;
const {random,typed,mutate,tree}=require('./trees')();
// Limits of validate that Validate.check omits on purpose: node count, depth,
// number of quantifiers, shape of the bound name.
function limited(t){
 let n=0,q=0,deep=false,name=false;
 (function walk(a,d){
  n++;if(d>32)deep=true;
  if(!Array.isArray(a))return;
  if(a[0]==='all'||a[0]==='ex'){q++;if(typeof a[1]==='string'&&!/^[a-zA-Z]/.test(a[1]))name=true}
  a.slice(1).forEach(b=>walk(b,d+1));
 })(t,0);
 return n>180||q>10||deep||name;
}
let skipped=0;
const accepted=[],rejected=[];
for(const {formula} of require('../corpus.json'))accepted.push(e.validate(e.parse(formula)));
for(let i=0;i<4000&&accepted.length<450;i++){
 const t=typed('b',new Map(),0);
 if(JSON.stringify(t).includes('null'))continue;
 for(const u of [t,mutate(t),mutate(mutate(t))]){
  try{e.validate(u);accepted.push(u)}catch{if(limited(u))skipped++;else if(rejected.length<600)rejected.push(u)}
 }
}
for(let i=0;i<20000&&accepted.length<500;i++){
 const t=random(0);
 try{e.validate(t);accepted.push(t)}catch{if(limited(t))skipped++;else if(rejected.length<900)rejected.push(t)}
}
const code=['import Validate','open MDA.Core MDA.Validate','set_option maxRecDepth 8192','set_option maxHeartbeats 4000000'];
accepted.forEach((t,i)=>code.push('def a'+i+' : Tree := '+tree(t)));
rejected.forEach((t,i)=>code.push('def r'+i+' : Tree := '+tree(t)));
code.push('def accepted : List (Tree × String) := ['+accepted.map((t,i)=>'(a'+i+', '+Q(e.print(t))+')').join(', ')+']',
 '#eval IO.println ("model-mismatch " ++ toString (accepted.filter (fun (t, p) => check (fun _ => none) t != some .b || (formula t).map Formula.text != some p)).length)');
// Rejected by JS: report how often the over-approximating model accepts.
code.push('def rejected : List Tree := ['+rejected.map((_,i)=>'r'+i).join(', ')+']',
 '#eval IO.println ("model-accepts " ++ toString (rejected.filter (fun t => check (fun _ => none) t == some .b)).length)',
 'def shadowed : Tree := '+tree(['all','y','X',['ex','x','X',['and',['all','x','X',['eq','x','x']],['eq','x','y']]]]),
 'example : check (fun _ => none) shadowed = none := by decide',
 'example : check (fun _ => none) (.n1 "open" (.leaf "free")) = none := by decide');
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-validate-'));
try{
 const file=path.join(dir,'ValidateCases.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:300000,env:process.env});
 if(p.error)throw p.error;
 const out=p.stdout+p.stderr;
 if(p.status!==0||out.includes('sorry'))throw Error(out.slice(0,1500));
 const extra=+out.match(/model-accepts (\d+)/)[1],miss=+out.match(/model-mismatch (\d+)/)[1];
 assert.equal(miss,0,'model rejects or mistranslates trees accepted by validate');
 assert.equal(extra,0,'model accepts trees rejected by validate');
 console.log('Validate:',accepted.length,'accepted trees matched,',rejected.length,'rejected trees also rejected by the model,',skipped,'rejected only by size limits, 2 negative controls')
}finally{fs.rmSync(dir,{recursive:true,force:true})}
