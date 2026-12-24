'use strict';
// Testimoni dei controesempi: witness estratto (WitnessJs) contro engine.js, e ricostruzione dello
// spazio da n e dagli aperti mostrati. Per ogni esito refuted di run si controlla che il testimone sia
// quello del primo indice con premessa 1 e conclusione 0 nella lista dei modelli, anche con catalogo
// vuoto, inverso e con duplicati. #eval, non una prova: la prova è in WitnessLink.lean.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process'),assert=require('node:assert/strict');
const src=fs.readFileSync(path.join(__dirname,'../engine.js'),'utf8');
const MDA=new Function('module',src+'\nreturn MDA')(undefined);
const all=require('../spaces.json').filter(m=>m.length<=3);
const Q=JSON.stringify;
const nums=l=>'(.arr ['+l.map(x=>'.num '+x).join(', ')+'])';
const pairs=[['(all x X (closed (sing x)))','(all A S (open A))'],['(all A S (open A))','(all x X (closed (sing x)))'],
 ['(all A O (closed A))','(all A S (sub (int A) A))'],['(all A S (same (cl A) A))','(all A O (closed A))'],
 ['(all A S (sub (int A) (cl A)))','(all A O (same (int (cl A)) A))']];
const cases=[];let empty=0;
for(const catalog of [[],all,all.slice().reverse(),[all[3],all[3],all.at(-1),all[3]]]){
 const e=MDA(catalog);
 for(const [source,goal] of pairs){
  const size=3,pool=e.models.filter(s=>s.m.length<=size);
  let target;const rows=[];
  for(const ev of e.run({source,goal,depth:2,max:30,size})){if(ev.done){target=ev.target;break}rows.push(ev.row)}
  for(const r of rows)for(const [res,a,b] of [[r.forward,r.bits,target],[r.back,target,r.bits]]){
   if(res.status!=='refuted'){continue}
   const i=[...a].findIndex((c,k)=>c==='1'&&b[k]==='0');
   assert.ok(i>=0);
   const m=pool[i],w=res.witness;
   assert.deepEqual(w,{n:m.m.length,opens:m.O.map(o=>m.X.filter(x=>(1<<x)&o))});
   // Ricostruzione: n e maschere degli aperti coincidono con il modello di indice i.
   assert.deepEqual(w.opens.map(ps=>ps.reduce((s,x)=>s+2**x,0)),m.O);
   cases.push({obj:'(.obj [("m", '+nums(m.m)+'), ("X", '+nums(m.X)+'), ("O", '+nums(m.O)+'), ("full", .num '+m.full+')])',
    js:Q(w),n:m.m.length,O:m.O});
  }
  if(!catalog.length){empty++;assert.ok(rows.every(r=>r.forward.status!=='refuted'&&r.back.status!=='refuted'))}
 }
}
assert.ok(cases.length>0);
const code=['import WitnessLink','open MDA.Js MDA.WitnessLink',
 'def showV : Val → String',
 '  | .obj [("n", .num n), ("opens", .arr os)] => "{\\"n\\":" ++ toString n ++ ",\\"opens\\":[" ++',
 '      String.intercalate "," (os.map fun o => match o with | .arr ps => "[" ++ String.intercalate "," (ps.map fun p => match p with | .num x => toString x | _ => "?") ++ "]" | _ => "?") ++ "]}"',
 '  | _ => "bad"',
 'def one (o : Val) (n : Nat) (O : List Nat) : String := match MDA.WitnessJs.witness 0 o ⟨fun _ => none, 0⟩ with',
 '  | .ok (v, _) => showV v ++ (match decodeW v with | some sp => if sp.n == n && sp.opens == O then "" else " decode" | none => " decode")',
 '  | .error _ => "error"',
 '#eval IO.println (String.intercalate "\\n" ['+cases.map(c=>'one '+c.obj+' '+c.n+' '+Q(c.O)).join(',\n ')+'])'];
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-witness-'));
try{
 const file=path.join(dir,'WitnessChecks.lean');
 fs.writeFileSync(file,code.join('\n'));
 const r=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:600000,maxBuffer:1<<26});
 if(r.error)throw r.error;
 assert.equal(r.status,0,(r.stdout+r.stderr).slice(0,1500));
 const got=r.stdout.trim().split(/\r?\n/);
 assert.equal(got.length,cases.length);
 cases.forEach((c,i)=>assert.equal(got[i],c.js,'testimone '+i));
 console.log('Witness:',cases.length,'refuted rows, extracted witness agrees with engine.js and decodes to the model at the first counterexample index;',
  empty,'campaigns with empty catalog have no refuted row');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
