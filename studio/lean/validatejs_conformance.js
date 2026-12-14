'use strict';
// Differential test: validate estratto da engine.js (ValidateJs) contro engine.validate.
// #eval sul codice generato, non una prova; la prova è in ValidateLink.lean.
// Il confronto è esatto: accettazione, valore restituito e rifiuto con fail,
// inclusi i limiti di dimensione, profondità, quantificatori e nome legato.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const assert=require('node:assert/strict');
const e=require('../engine')(require('../spaces.json'));
const {random,typed,mutate}=require('./trees')();
const Q=s=>JSON.stringify(s);
function val(v){
 if(typeof v==='string')return '(.str '+Q(v)+')';
 if(Number.isInteger(v)&&v>=0)return '(.num '+v+')';
 if(Array.isArray(v))return '(.arr ['+v.map(val).join(', ')+'])';
 if(v instanceof Map)return '(.map ['+[...v].map(([k,w])=>'('+Q(k)+', '+val(w)+')').join(', ')+'])';
 if(v&&typeof v==='object')return '(.obj ['+Object.entries(v).map(([k,w])=>'('+Q(k)+', '+val(w)+')').join(', ')+'])';
 throw Error('valore non codificabile');
}
const cases=[];
const add=(t,gens)=>{
 let out;try{e.validate(t,gens);out='ok'}catch{out='fail'}
 cases.push({t,gens,out});
};
for(const {formula} of require('../corpus.json'))add(e.parse(formula));
for(let i=0;i<300;i++){const t=typed('b',new Map(),0);if(Q(t).includes('null'))continue;add(t);add(mutate(t));add(mutate(mutate(t)))}
for(let i=0;i<600;i++)add(random(0));
// Limiti: profondità, nodi, quantificatori, nome legato.
let deep='x';for(let i=0;i<34;i++)deep=['cl',deep];add(['all','x','X',['open',deep]]);
let wide=['eq','x','x'];for(let i=0;i<95;i++)wide=['and',wide,['eq','x','x']];add(['all','x','X',wide]);
let qs=['eq','x','x'];for(let i=0;i<11;i++)qs=['all','y'+i,'X',qs];add(['all','x','X',qs]);
add(['all','1x','X',['eq','1x','1x']]);add(['all','_x','X',['eq','_x','_x']]);
add([['and'],['open','A'],['open','A']]);add([['not'],['all','x','X',['eq','x','x']]]);add([]);add(['and']);add(['all','x','X',['eq','x','x'],'extra']);
// Generatori: Map di oggetti con il campo sort.
const gens=new Map([['Orb',{sort:'s',options:[]}],['Pr',{sort:'b',options:[]}]]);
add(['all','A','S',['open',['Orb','A']]],gens);add(['all','A','S',['Pr',['open','A']]],gens);
add(['all','A','S',['Pr','A']],gens);add(['all','A','S',['Orb',['open','A']]],gens);
const code=['import ValidateJs','open MDA.Js MDA.ValidateJs','set_option maxRecDepth 100000',
 'def st0 : St := ⟨fun _ => none, 0⟩',
 'def res (t g : Val) : String := match (validate 300 t g).run st0 with',
 '  | .ok (v, _) => if decide (reprStr v = reprStr t) then "ok" else "value"',
 '  | .error .fail => "fail" | .error .unsupported => "unsupported" | .error .fuel => "fuel" | .error .limit => "limit"'];
cases.forEach((c,i)=>code.push('def c'+i+' : Val × Val := ('+val(c.t)+', '+(c.gens?val(c.gens):'.undef')+')'));
code.push('def all : List (Val × Val) := ['+cases.map((_,i)=>'c'+i).join(', ')+']',
 '#eval IO.println (String.intercalate " " (all.map (fun c => res c.1 c.2)))');
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-validatejs-'));
try{
 const file=path.join(dir,'ValidateJsCases.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:600000,env:process.env,maxBuffer:1<<26});
 if(p.error)throw p.error;
 const out=(p.stdout+p.stderr).trim();
 if(p.status!==0)throw Error(out.slice(0,1500));
 const got=out.split('\n').pop().split(' ');
 assert.equal(got.length,cases.length);
 const bad=cases.map((c,i)=>[c,got[i]]).filter(([c,g])=>c.out!==g);
 if(bad.length)throw Error(bad.length+' differenze, prima: '+Q(bad[0][0].t)+' JS '+bad[0][0].out+' Lean '+bad[0][1]);
 const ok=cases.filter(c=>c.out==='ok').length;
 console.log('ValidateJs:',cases.length,'trees, extracted validate agrees with engine.js ('+ok+' accepted, '+(cases.length-ok)+' rejected, 4 with generators)');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
