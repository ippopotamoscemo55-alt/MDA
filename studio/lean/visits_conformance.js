'use strict';
// Differential test of Visits.execTB (Lean, #eval) against engine.decide:
// same boolean or LIMIT and same remaining visits, on corpus and typed random
// trees, over spaces with and without family tables. Not a kernel proof.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const assert=require('node:assert/strict');
const e=require('../engine')(require('../spaces.json'));
const {typed,tree}=require('./trees')();
const L=a=>'['+a.join(', ')+']';
const trees=require('../corpus.json').map(({formula})=>e.validate(e.parse(formula)));
for(let i=0;i<3000&&trees.length<250;i++){
 const t=typed('b',new Map(),0);
 try{e.validate(t);trees.push(t)}catch{}
}
const picks=[0,1,2,3,5,8,12,20,40,80,120,185].map(i=>e.models[i]);
const budgets=[7,40,400,4000];
const expected=[];
for(const m of picks)for(const t of trees)for(const b of budgets){
 const budget={left:b};let r;
 try{r=(e.decide(t,m,budget)?'1':'0')+budget.left}catch(x){if(typeof x!=='symbol')throw x;r='L'}
 expected.push(r);
}
const code=['import Validate','import Visits','open MDA.Core MDA.Validate MDA.Tables MDA.Visits'];
picks.forEach((s,i)=>code.push('def t'+i+' : Tables := ⟨'+[s.X.length,s.full,L(s.X),L(s.S),L(s.O),L(s.C),
 s.F?'some '+L(s.F):'none',L(s.unions||[]),L(s.interior)].join(', ')+'⟩'));
trees.forEach((t,i)=>code.push('def f'+i+' : Formula := ((formula '+tree(t)+').getD (.atom (.eq "x" "x")))'));
code.push('def models : List Tables := ['+picks.map((_,i)=>'t'+i).join(', ')+']',
 'def fs : List Formula := ['+trees.map((_,i)=>'f'+i).join(', ')+']',
 'def render (r : Option (Bool × Env × Nat)) : String := match r with | none => "L" | some (b, _, k) => (if b then "1" else "0") ++ toString k',
 '#eval do for m in models do for f in fs do for b in ['+budgets.join(', ')+'] do IO.println ("r " ++ render (execTB m f (fun _ => 0) b))');
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-visits-'));
try{
 const file=path.join(dir,'VisitCases.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:600000,env:process.env,maxBuffer:1<<26});
 if(p.error)throw p.error;
 const out=p.stdout+p.stderr;
 if(p.status!==0||out.includes('sorry'))throw Error(out.slice(0,1500));
 const actual=p.stdout.split(/\r?\n/).filter(l=>l.startsWith('r ')).map(l=>l.slice(2));
 assert.equal(actual.length,expected.length);
 const bad=actual.findIndex((r,i)=>r!==expected[i]);
 assert.equal(bad,-1,'first mismatch at '+bad+': lean '+actual[bad]+' js '+expected[bad]);
 const limits=expected.filter(r=>r==='L').length;
 console.log('Visits:',expected.length,'runs matched (value and remaining visits),',limits,'LIMIT')
}finally{fs.rmSync(dir,{recursive:true,force:true})}
