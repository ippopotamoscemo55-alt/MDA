'use strict';
// Differential test: parse estratto da engine.js (ParseJs) contro engine.parse.
// #eval sul codice generato, non una prova. Il confronto è esatto: albero
// restituito oppure rifiuto con fail, inclusi i limiti di lunghezza, profondità,
// arità della notazione ed espansione. Unica differenza ammessa: un testo con
// caratteri fuori dal piano di base dà `unsupported` (la lunghezza JS conta
// unità UTF-16, JsLib la rifiuta).
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const assert=require('node:assert/strict');
const e=require('../engine')(require('../spaces.json'));
const {random,typed,mutate}=require('./trees')();
const Q=JSON.stringify;
const lstr=s=>'"'+[...s].map(c=>{const k=c.codePointAt(0);
 if(c==='"'||c==='\\')return '\\'+c;
 if(k<32||k>126)return k>0xFFFF?c:'\\u'+k.toString(16).padStart(4,'0');
 return c}).join('')+'"';
function val(v){
 if(typeof v==='string')return '(.str '+lstr(v)+')';
 if(Array.isArray(v))return '(.arr ['+v.map(val).join(', ')+'])';
 throw Error('valore non codificabile');
}
const nonBmp=s=>[...s].some(c=>c.codePointAt(0)>0xFFFF);
const cases=[];
const add=s=>{
 let out;try{out=val(e.parse(s))}catch{out=null}
 cases.push({s,out});
};
let seed=777;const rnd=n=>(seed=(seed*1103515245+12345)%2147483648)%n;
const junk=['(',')',' ','\t','\n','x','A','@','$','_','1','é',' ','@ext','@member',' '];
function noise(s){
 const i=rnd(s.length+1),k=rnd(3);
 if(k===0)return s.slice(0,i)+s.slice(i+1);
 if(k===1)return s.slice(0,i)+junk[rnd(junk.length)]+s.slice(i);
 const j=rnd(s.length+1);return s.slice(0,Math.min(i,j))+s.slice(Math.max(i,j));
}
const seeds=[];
for(const {formula} of require('../corpus.json'))seeds.push(formula);
for(const s of ['(@ext A)','(@boundary (cl A))','(@clopen B)','(@isolated x)','(@adherent x A)','(@nbd x A)',
 '(@limit x (neg A))','(all x X (ex A O (and (in x A) (@member A f))))','(@union f)','(@ext (@boundary A))',
 '(@limit (@ext A) B)','(@ext A B)','(@nbd x)','(@clopen)','@ext','(and @ext A)'])seeds.push(s);
for(let i=0;i<200;i++){const t=typed('b',new Map(),0);if(!Q(t).includes('null')){seeds.push(e.print(t));seeds.push(e.print(mutate(t)))}}
for(let i=0;i<300;i++)seeds.push(e.print(random(0)));
for(const s of seeds){add(s);let m=s;for(let k=0;k<3;k++){m=noise(m);add(m)}}
// Limiti.
const nest=n=>'('.repeat(n)+'a'+')'.repeat(n);
for(const n of [31,32,33])add('(x '.repeat(n)+'y'+')'.repeat(n));
add(nest(2));add('');add('   ');add(')');add('(');add('()');add('(a b) c');add('a b');add('(a)');add('((a) b)');
add('x'+'y'.repeat(30));add('x'+'y'.repeat(31));add('$x');add('$$x');add('1x');add('_x');add('@foo');add('(@member)');
const long='(and '+'x '.repeat(1197)+')';add(long);add(long+' ');add(long+'  ');
add('a'.repeat(2400));add('a'.repeat(2401));
let big='A';for(let i=0;i<9;i++)big='(@boundary '+big+')';add(big);
let big2='A';for(let i=0;i<6;i++)big2='(@boundary '+big2+')';add(big2);
add('(and x\u{1D538})');
const code=['import ParseJs','open MDA.Js MDA.ParseJs','set_option maxRecDepth 100000',
 'def st0 : St := ⟨fun _ => none, 0⟩',
 'def res (s : String) (want : Option Val) : String := match (parse 5000 (.str s)).run st0, want with',
 '  | .ok (v, _), some w => if decide (reprStr v = reprStr w) then "ok" else "value"',
 '  | .ok _, none => "accepted"',
 '  | .error .fail, none => "fail"',
 '  | .error .fail, some _ => "rejected"',
 '  | .error .unsupported, _ => "unsupported" | .error .fuel, _ => "fuel" | .error .limit, _ => "limit"'];
cases.forEach((c,i)=>code.push('def c'+i+' : String × Option Val := ('+lstr(c.s)+', '+(c.out?'some '+c.out:'none')+')'));
code.push('def all : List (String × Option Val) := ['+cases.map((_,i)=>'c'+i).join(', ')+']',
 '#eval IO.println (String.intercalate " " (all.map (fun c => res c.1 c.2)))');
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-parsejs-'));
try{
 const file=path.join(dir,'ParseJsCases.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=spawnSync(process.env.LEAN||'lean',['--tstack=1048576',file],{encoding:'utf8',timeout:900000,env:process.env,maxBuffer:1<<26});
 if(p.error)throw p.error;
 const out=(p.stdout+p.stderr).trim();
 if(p.status!==0)throw Error(out.slice(0,1500));
 const got=out.split('\n').pop().split(' ');
 assert.equal(got.length,cases.length);
 const want=c=>c.out?'ok':'fail';
 const bad=cases.map((c,i)=>[c,got[i]]).filter(([c,g])=>g!==want(c)&&!(g==='unsupported'&&nonBmp(c.s)));
 if(bad.length)throw Error(bad.length+' differenze, prima: '+Q(bad[0][0].s.slice(0,200))+' JS '+want(bad[0][0])+' Lean '+bad[0][1]);
 const ok=cases.filter(c=>c.out).length,un=got.filter(g=>g==='unsupported').length;
 console.log('ParseJs:',cases.length,'strings, extracted parse agrees with engine.js ('+ok+' accepted, '+(cases.length-ok)+' rejected, '+un+' outside the BMP)');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
