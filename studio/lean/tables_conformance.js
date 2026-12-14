'use strict';
// Kernel check (by decide) that the tables built by engine.js model(m)
// pass Tables.sound for every space in spaces.json.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const e=require('../engine')(require('../spaces.json'));
const L=a=>'['+a.join(', ')+']';
const code=['import DecideLink','open MDA.Tables','set_option maxRecDepth 100000','set_option maxHeartbeats 0'];
e.models.forEach((s,i)=>{
 code.push('def t'+i+' : Tables := ⟨'+[s.X.length,s.full,L(s.X),L(s.S),L(s.O),L(s.C),
  s.F?'some '+L(s.F):'none',L(s.unions||[]),L(s.interior)].join(', ')+'⟩',
  'example : t'+i+'.sound = true := by decide',
  'example : MDA.DecideLink.shape t'+i+' = true := by decide');
});
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-tables-'));
try{
 const file=path.join(dir,'TableCases.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:1200000,env:process.env});
 if(p.error)throw p.error;
 const out=p.stdout+p.stderr;
 if(p.status!==0||out.includes('sorry'))throw Error(out.slice(0,1500));
 console.log('Tables:',e.models.length,'spaces, model(m) tables sound and shaped by decide')
}finally{fs.rmSync(dir,{recursive:true,force:true})}
