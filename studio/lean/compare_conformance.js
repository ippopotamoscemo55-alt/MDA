'use strict';
// Confronto delle firme: check estratto da run (CompareJs) contro il sorgente di check in engine.js,
// valutato in isolamento con witness e pool di prova. Coppie di firme complete, con ?, invertite
// e disallineate; poi gli esiti forward e back di campagne reali. #eval, non una prova:
// la prova è in CompareLink.lean.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const assert=require('node:assert/strict');
const acorn=require(process.env.ACORN||'acorn');
const src=fs.readFileSync(path.join(__dirname,'../engine.js'),'utf8');
const ast=acorn.parse(src,{ecmaVersion:2022});
let run,node;
(function walk(n){if(!n||typeof n!=='object')return;
 if(n.type==='FunctionDeclaration'&&n.id.name==='run')run=n;
 if(run&&n.type==='FunctionDeclaration'&&n.id.name==='check'&&n.start>run.start&&n.end<run.end)node=n;
 for(const k in n){const v=n[k];Array.isArray(v)?v.forEach(walk):walk(v)}})(ast);
assert.ok(node,'check assente in run');
const pool=Array.from({length:64},(_,i)=>i);
const check=new Function('witness','pool',src.slice(node.start,node.end)+'\nreturn check;')(i=>i,pool);
const out=r=>r.status+(r.witness!==undefined?':'+r.witness:'');
let seed=777;const rnd=n=>(seed=(seed*1103515245+12345)%2147483648)%n;
const word=n=>Array.from({length:n},()=>'01?'[rnd(3)]).join('');
const pairs=[['1',''],['','0'],['1','0'],['?1','10'],['1?','?0'],['10','0?'],['??','??'],['0101','1010']];
for(let i=0;i<600;i++){const n=rnd(12);const a=word(n);const m=rnd(5)===0?rnd(12):n;pairs.push([a,word(m)],[word(m),a])}
// Firme di campagne reali: forward = check(bits, target), back = check(target, bits).
const e=require('../engine')(require('../spaces.json'));
let rows=0;
for(const c of [{source:'(all x X (eq x x))',depth:2,max:40,size:3},
  {source:'(all A S (sub (int A) (cl A)))',depth:2,max:40,size:4},
  {source:'(all A O (open (cl A)))',goal:'(all A S (closed (cl A)))',depth:2,max:40,size:4}]){
 let target;
 for(const ev of e.run(c)){
  if(ev.done){target=ev.target;break}
  const {bits,forward,back}=ev.row;rows++;
  pairs.push([bits,null,forward],[null,bits,back]);
 }
 for(const p of pairs)if(p[0]===null)p[0]=target;else if(p[1]===null)p[1]=target;
}
const cases=pairs.map(([a,b,real])=>{
 const r=check(a,b);
 if(real){assert.equal(real.status,r.status);if(r.status==='refuted')assert.ok(real.witness)}
 return {a,b,js:out(r)};
});
assert.equal(check('1','').status,'bounded');
assert.equal(check('1?','?0').status,'unknown');
assert.equal(check('?1','10').status,'refuted');
const Q=JSON.stringify;
const code=['import CompareJs','open MDA.Js','set_option maxRecDepth 100000',
 'def st0 : St := ⟨fun _ => none, 0⟩',
 'def pool : Val := .arr ((List.range 64).map (fun i => .num (Int.ofNat i)))',
 'def show1 : Val → String',
 '  | .obj [("status", .str s), ("witness", .num i)] => s ++ ":" ++ toString i',
 '  | .obj [("status", .str s)] => s',
 '  | _ => "value"',
 'def res (a b : String) : String := match (MDA.CompareJs.check (fun p => pure p) pool 100 (.str a) (.str b)).run st0 with',
 '  | .ok (v, _) => show1 v',
 '  | .error .fail => "fail" | .error .unsupported => "unsupported" | .error .fuel => "fuel" | .error .limit => "limit"',
 'def all : List (String × String) := ['+cases.map(c=>'('+Q(c.a)+', '+Q(c.b)+')').join(', ')+']',
 '#eval IO.println (String.intercalate " " (all.map (fun c => res c.1 c.2)))'];
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-compare-'));
try{
 const file=path.join(dir,'CompareCases.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:600000,env:process.env,maxBuffer:1<<26});
 if(p.error)throw p.error;
 const res=(p.stdout+p.stderr).trim();
 if(p.status!==0)throw Error(res.slice(0,1500));
 const got=res.split('\n').pop().split(' ');
 assert.equal(got.length,cases.length);
 const diff=cases.map((c,i)=>[c,got[i]]).filter(([c,g])=>c.js!==g);
 if(diff.length)throw Error(diff.length+' differenze, prima: '+Q(diff[0][0])+' Lean '+diff[0][1]);
 const n=s=>cases.filter(c=>c.js.startsWith(s)).length;
 console.log('Compare:',cases.length,'signature pairs ('+rows+' rows of real campaigns, forward and back), extracted check agrees with engine.js ('+
  n('refuted')+' refuted, '+n('unknown')+' unknown, '+n('bounded')+' bounded)');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
