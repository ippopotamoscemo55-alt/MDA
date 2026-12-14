'use strict';
// Differential test: Lean model of validate against the real engine.validate.
// #eval comparison, not a kernel proof; the negative controls use decide.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const assert=require('node:assert/strict');
const e=require('../engine')(require('../spaces.json'));
const gen=require('../certificate')(e,require('../checker')(e));
const Q=JSON.stringify;
function tree(t){
 if(typeof t==='string')return '(.leaf '+Q(t)+')';
 if(!Array.isArray(t)||typeof t[0]!=='string'||t.length<2||t.length>4)return '.other';
 return '(.n'+(t.length-1)+' '+Q(t[0])+' '+t.slice(1).map(tree).join(' ')+')';
}
// Deterministic pseudo-random trees, valid and invalid.
let seed=12345;const rnd=n=>(seed=(seed*1103515245+12345)%2147483648)%n;
const ops=['and','or','imp','iff','not','in','eq','sub','disj','same','open','closed','cl','int','neg','meet','join','sing','@member','@union','all','ex','foo'];
const names=['x','y','A','B','f','X'],doms=['X','S','O','C','F','Z'];
function random(d){
 if(d>4||rnd(4)===0)return names[rnd(names.length)];
 const op=ops[rnd(ops.length)];
 if(op==='all'||op==='ex')return [op,names[rnd(names.length)],doms[rnd(doms.length)],random(d+1)];
 const n=1+rnd(3);return [op,...Array.from({length:n},()=>random(d+1))];
}
// Typed generator: well-scoped trees, then single mutations near the boundary.
function typed(want,ctx,d){
 const of=k=>[...ctx].filter(([,v])=>v===k).map(([x])=>x);
 const pick=a=>a[rnd(a.length)];
 if(want==='p')return of('X').length?pick(of('X')):null;
 if(want==='f')return of('F').length?pick(of('F')):null;
 if(want==='s'){
  const sets=[...of('S'),...of('O'),...of('C')];
  const c=rnd(d>3?2:6);
  if(c===0&&sets.length)return pick(sets);
  if(c===1&&of('X').length)return ['sing',pick(of('X'))];
  if(c===2)return [pick(['cl','int','neg']),typed('s',ctx,d+1)||['sing','x0']];
  if(c===3&&of('F').length)return ['@union',pick(of('F'))];
  if(c===4)return [pick(['meet','join']),typed('s',ctx,d+1)||'A',typed('s',ctx,d+1)||'A'];
  return sets.length?pick(sets):(of('X').length?['sing',pick(of('X'))]:null);
 }
 if(d>6){const w='w'+d;return ctx.has(w)?['not',['open',['sing',w]]]:['all',w,'X',['eq',w,w]]}
 const c=rnd(d>3?3:8);
 if(c===0||ctx.size===0){
  const x='v'+d+rnd(3);if(ctx.has(x))return typed('b',ctx,d+1);
  const k=pick(['X','S','O','C','F']);
  return [pick(['all','ex']),x,k,typed('b',new Map(ctx).set(x,k),d+1)];
 }
 if(c===1&&of('X').length>0)return ['eq',typed('p',ctx,d),typed('p',ctx,d)];
 if(c===2&&of('X').length>0){const s=typed('s',ctx,d+1);if(s)return ['in',typed('p',ctx,d),s]}
 if(c===3){const s=typed('s',ctx,d+1);if(s)return [pick(['open','closed']),s]}
 if(c===4){const a=typed('s',ctx,d+1),b=typed('s',ctx,d+1);if(a&&b)return [pick(['sub','disj','same']),a,b]}
 if(c===5&&of('F').length){const s=typed('s',ctx,d+1);if(s)return ['@member',s,pick(of('F'))]}
 if(c===6)return ['not',typed('b',ctx,d+1)];
 return [pick(['and','or','imp','iff']),typed('b',ctx,d+1),typed('b',ctx,d+1)];
}
function mutate(t){
 if(typeof t==='string')return pick2([t,'zz','X','all']);
 const u=[...t],i=rnd(u.length);
 if(i===0)u[0]=pick2(['and','in','eq','sub','meet','sing','not','all','ex','open']);
 else u[i]=rnd(3)?mutate(u[i]):pick2(['x','v00','A',['sing','v00']]);
 return u;
}
function pick2(a){return a[rnd(a.length)]}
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
