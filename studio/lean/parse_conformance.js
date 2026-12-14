'use strict';
// Differential test of Parse.lean/Lex.lean against engine.parse and print.
// JS side: parse(print(t)) deep-equals t. Lean side (#eval, not a kernel proof):
// printC agrees with print and term(lex(printC t)) rebuilds t.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const assert=require('node:assert/strict');
const e=require('../engine')(require('../spaces.json'));
const Q=JSON.stringify;
function sx(t){
 if(typeof t==='string')return '(.atom '+Q(t)+')';
 return '(.list '+t.reduceRight((acc,x)=>'(.cons '+sx(x)+' '+acc+')','.nil')+')';
}
const trees=require('../corpus.json').map(({formula})=>e.parse(formula));
// Notation is expanded by parse: its output must round-trip too.
for(const s of ['(@ext A)','(@boundary (cl A))','(@clopen B)','(@isolated x)','(@adherent x A)','(@nbd x A)','(@limit x (neg A))',
 '(all x X (ex A O (and (in x A) (@member A f))))','(@union f)'])trees.push(e.parse(s));
for(const t of trees)assert.deepEqual(e.parse(e.print(t)),t);
const code=['import Lex','open MDA.Parse MDA.Lex'];
trees.forEach((t,i)=>code.push('def s'+i+' : Sx := '+sx(t)));
code.push('def cases : List (Sx × String) := ['+trees.map((t,i)=>'(s'+i+', '+Q(e.print(t))+')').join(', ')+']',
 '#eval IO.println ("parse-mismatch " ++ toString (cases.filter (fun (t, p) => String.mk (printC t) != p || wf symOk t != true || (term symOk (size t) (lex (printC t))).isNone)).length)');
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-parse-'));
try{
 const file=path.join(dir,'ParseCases.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:300000,env:process.env});
 if(p.error)throw p.error;
 const out=p.stdout+p.stderr;
 if(p.status!==0||out.includes('sorry'))throw Error(out.slice(0,1500));
 assert.equal(+out.match(/parse-mismatch (\d+)/)[1],0);
 console.log('Parse:',trees.length,'trees, JS round trip and Lean printC/lex/term agree')
}finally{fs.rmSync(dir,{recursive:true,force:true})}
