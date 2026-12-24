'use strict';
// Differential test only. Lean #eval is not a kernel proof.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const e=require('../engine')(require('../spaces.json'));
const gen=require('../certificate')(e,require('../checker')(e));
const corpus=require('../corpus.json');
const code=[fs.readFileSync(path.join(__dirname,'Core.lean'),'utf8'),'open MDA.Core',
 'set_option maxRecDepth 8192','set_option maxHeartbeats 4000000'];
const cases=corpus.map(({formula})=>e.validate(e.parse(formula)));
for(const [i,t] of cases.entries()){
 code.push('def f'+i+' : Formula := '+gen.syntax(t),
  'example : f'+i+'.text = '+JSON.stringify(e.print(t))+' := rfl',
  'example : f'+i+'.ok (fun _ => none) = true := by decide')
}
code.push('example : (Formula.univ "x" .S (.atom (.eq "x" "x"))).ok (fun _ => none) = false := by decide',
 'example : (Formula.atom (.opened (.var "free"))).ok (fun _ => none) = false := by decide',
 'example : (Formula.univ "x" .X (.exist "x" .X (.atom (.eq "x" "x")))).ok (fun _ => none) = false := by decide',
 'def allCases : List Formula := ['+cases.map((_,i)=>'f'+i).join(',')+']');
const expected=[];
for(const m of e.models.filter(m=>m.X.length<=3)){
 const bits=cases.map(t=>e.decide(t,m,{left:3000000})?'1':'0').join('');
 expected.push(bits);
 code.push('#eval IO.println ("bits " ++ String.mk (allCases.map (fun f => if f.run ⟨'+m.X.length+', ['+m.O.join(',')+']⟩ (fun _ => 0) then \'1\' else \'0\')))')
}
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-core-'));
try{
 const file=path.join(dir,'RoundTrip.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:90000});
 if(p.error)throw p.error;
 if(p.status!==0||p.stdout.includes('sorry'))throw Error((p.stdout+p.stderr).slice(0,800));
 const actual=p.stdout.split(/\r?\n/).filter(l=>l.startsWith('bits ')).map(l=>l.slice(5));
 require('node:assert/strict').deepEqual(actual,expected);
 console.log('Core:',cases.length,'statements,',cases.length*actual.length,'evaluations, 3 invalid scopes rejected')
}finally{fs.rmSync(dir,{recursive:true,force:true})}
