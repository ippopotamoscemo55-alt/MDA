'use strict';
// Exercise the real run loop. Change only the initial per-signature allowance.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process'),assert=require('node:assert/strict');
const src=fs.readFileSync(path.join(__dirname,'../engine.js'),'utf8');
const needle='budget={left:3000000}';
assert.equal(src.split(needle).length,2);
const MDA=new Function('module',src.replace(needle,'budget={left:spaces.allowance}')+'\nreturn MDA')(undefined);
const spaces=require('../spaces.json').filter(m=>m.length<=2);
const code=['import ExtractedScan','open MDA.Core MDA.Signature','set_option maxRecDepth 8192'];
const formulas=require('../corpus.json').map(c=>c.formula);
let extracted=0,cases=0,partial=0,groups=0;
for(const catalog of [[],spaces,spaces.slice().reverse(),[spaces[0],spaces[0],spaces.at(-1)]]){
 const e=MDA(catalog),writer=require('../certificate')(e,null),id=groups++;
 code.push('def pool'+id+' : List Space := ['+e.models.map(m=>'⟨'+m.X.length+',['+m.O.join(',')+']⟩').join(',')+']');
 const tables=e.models.map(m=>'⟨'+[m.X.length,m.full,m.X,m.S,m.O,m.C,m.F,m.unions,m.interior]
  .map((x,i)=>(i===6?'some ':'')+JSON.stringify(x)).join(',')+'⟩');
 code.push('def ts'+id+' : List MDA.Tables.Tables := ['+tables.join(',')+']');
 for(const [j,source] of formulas.entries()){
  const tree=e.validate(e.parse(source)),limits=new Set([0,1,3000000]);
  let cost=0;
  for(const m of e.models){
   const b={left:3000000};e.decide(tree,m,b);cost+=3000000-b.left;
   limits.add(cost-1);limits.add(cost);limits.add(cost+1)
  }
  const f='f'+j;
  if(!id)code.push('def '+f+' : Formula := '+writer.syntax(tree));
  const tests=['required '+f+' pool'+id+' == '+cost];
  for(const fuel of limits){
   catalog.allowance=fuel;
   const [event,summary]=e.run({source,size:2,depth:0,max:1});
   const bits=event.row.bits;
   assert.equal(bits,summary.target);assert.equal(bits.length,catalog.length);
   assert.match(bits,/^[01]*\?*$/);assert.equal(bits.includes('?'),fuel<cost);
   if(bits.includes('?'))partial++;
   tests.push('signature '+f+' pool'+id+' '+fuel+' == '+JSON.stringify(bits));
   if(j<5){
    tests.push('(match MDA.ExtractedScan.run (MDA.DecideLink.encF '+f+') 100 ts'+id+' '+fuel+
     ' with | .ok xs => String.mk xs == '+JSON.stringify(bits)+' | _ => false)');
    extracted++
   }
   cases++
  }
  code.push('#eval IO.println (if ['+tests.join(',')+'].all id then "ok" else "bad '+f+' pool'+id+'")')
 }
}
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-signatures-'));
try{
 const file=path.join(dir,'SignatureChecks.lean');
 fs.writeFileSync(file,code.join('\n'));
 const r=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:180000});
 if(r.error)throw r.error;
 assert.equal(r.status,0,(r.stdout+r.stderr).slice(-600));
 assert.equal(r.stdout.split(/\r?\n/).filter(l=>l==='ok').length,groups*formulas.length,r.stdout.match(/bad .*/g)?.join(','));
 console.log('Signature:',cases,'runs,',partial,'partial,',groups*formulas.length,'exact thresholds,',extracted,'extracted scans')
}finally{fs.rmSync(dir,{recursive:true,force:true})}
