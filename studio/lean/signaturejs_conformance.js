'use strict';
// signature estratta da run (SignatureJs) contro il ciclo reale di engine.js. Il budget iniziale
// {left:3000000} è sostituito nel sorgente con valori piccoli, e per ciascuno si rigenera
// l'estrazione: così si esercitano LIMIT, padEnd e break. Cataloghi vuoto, ordinato, inverso e con
// duplicati. Un errore diverso da LIMIT (carburante di decide esaurito) deve restare un errore.
// #eval, non una prova: la prova è in SignatureLink.lean.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process'),assert=require('node:assert/strict');
const src=fs.readFileSync(path.join(__dirname,'../engine.js'),'utf8');
const needle='budget={left:3000000}';
assert.equal(src.split(needle).length,2);
const MDA=new Function('module',src.replace(needle,'budget={left:spaces.allowance}')+'\nreturn MDA')(undefined);
const spaces=require('../spaces.json').filter(m=>m.length<=2);
const formulas=require('../corpus.json').map(c=>c.formula).slice(0,12);
const allowances=[0,1,2,3,5,8,13,40,150,600,3000000];
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-sigjs-'));
const Q=JSON.stringify;
const val=t=>Array.isArray(t)?'(.arr ['+t.map(val).join(', ')+'])':'(.str '+Q(t)+')';
try{
 const mods=[];
 for(const [i,a] of allowances.entries()){
  const file=path.join(dir,'engine'+i+'.js');
  fs.writeFileSync(file,src.replace(needle,'budget={left:'+a+'}'));
  const r=spawnSync('node',[path.join(__dirname,'extract.js'),file],{encoding:'utf8',env:dict({MDA_EXTRACT:'signature'})});
  assert.equal(r.status,0,r.stderr);
  const name='SigA'+i;
  fs.writeFileSync(path.join(dir,name+'.lean'),r.stdout.replaceAll('MDA.SignatureJs','MDA.'+name));
  const c=spawnSync(process.env.LEAN||'lean',[name+'.lean','-o',name+'.olean'],{cwd:dir,encoding:'utf8',
   env:{...process.env,LEAN_PATH:[dir,process.env.LEAN_PATH].filter(Boolean).join(path.delimiter)}});
  assert.equal(c.status,0,c.stdout+c.stderr);
  mods.push(name);
  if(a===3000000){
   // Stessa estrazione con il budget iniziale come parametro: confini fra modelli per ogni formula.
   let t=r.stdout.replaceAll('MDA.SignatureJs','MDA.SigP');
   assert.equal(t.split('setLeft (3000000)').length,2);
   t=t.replace('def signature (j_pool','def signature (n0 : Nat) (j_pool').replace('setLeft (3000000)','setLeft (Int.ofNat n0)');
   fs.writeFileSync(path.join(dir,'SigP.lean'),t);
   const c2=spawnSync(process.env.LEAN||'lean',['SigP.lean','-o','SigP.olean'],{cwd:dir,encoding:'utf8',
    env:{...process.env,LEAN_PATH:[dir,process.env.LEAN_PATH].filter(Boolean).join(path.delimiter)}});
   assert.equal(c2.status,0,c2.stdout+c2.stderr);
  }
 }
 function dict(o){return {...process.env,...o}}
 const code=[...mods.map(m=>'import '+m),'import SigP','import DecideLink','open MDA.Js MDA.DecideLink','set_option maxRecDepth 8192',
  'def st0 : St := ⟨fun _ => none, 0⟩',
  'def res (r : Except Exc (Val × St)) : String := match r with',
  '  | .ok (.str s, _) => "@" ++ s | .ok _ => "value" | .error .limit => "limit" | .error .fuel => "@fuel"',
  '  | .error .fail => "fail" | .error .unsupported => "unsupported"'];
 const checks=[];let groups=0,partial=0,boundary=0;
 for(const catalog of [[],spaces,spaces.slice().reverse(),[spaces[0],spaces[0],spaces.at(-1)]]){
  const e=MDA(catalog),id=groups++;
  const tables=e.models.map(m=>'⟨'+[m.X.length,m.full,m.X,m.S,m.O,m.C,m.F,m.unions,m.interior]
   .map((x,i)=>(i===6?'some ':'')+Q(x)).join(',')+'⟩');
  code.push('def pool'+id+' : Val := .arr ((['+tables.join(',')+'] : List MDA.Tables.Tables).map encS)');
  for(const [j,source] of formulas.entries()){
   const tree=e.validate(e.parse(source));
   for(const [i,a] of allowances.entries()){
    catalog.allowance=a;
    const [event]=e.run({source,size:2,depth:0,max:1});
    const bits=event.row.bits;
    if(bits.includes('?'))partial++;
    checks.push([bits,'res (MDA.'+mods[i]+'.signature pool'+id+' (fun x y => MDA.DecideJs.decide 100 x y) 10 '+val(tree)+' st0)']);
   }
   // Esaurimento al primo modello e al confine fra due modelli consecutivi.
   let cost=0;const bounds=new Set();
   for(const m of e.models){
    const b={left:3000000};e.decide(tree,m,b);cost+=3000000-b.left;
    bounds.add(cost-1);bounds.add(cost);bounds.add(cost+1);
   }
   for(const a of j<6?[...bounds].filter(x=>x>=0):[]){
    catalog.allowance=a;
    const [ev]=e.run({source,size:2,depth:0,max:1});const bits=ev.row.bits;
    if(bits.includes('?'))partial++;
    boundary++;
    checks.push([bits,'res (MDA.SigP.signature '+a+' pool'+id+' (fun x y => MDA.DecideJs.decide 100 x y) 10 '+val(tree)+' st0)']);
   }
   // Ricorsore esaurito: decide con carburante 1 dà fuel, che signature non trasforma in '?'.
   if(catalog.length&&Array.isArray(tree[3]))
    checks.push(['fuel','res (MDA.'+mods.at(-1)+'.signature pool'+id+' (fun x y => MDA.DecideJs.decide 1 x y) 10 '+val(tree)+' st0)']);
  }
 }
 for(let i=0;i<checks.length;i+=40)
  code.push('#eval IO.println (String.intercalate "\\n" ['+checks.slice(i,i+40).map(c=>c[1]).join(',\n ')+'])');
 const file=path.join(dir,'SigChecks.lean');
 fs.writeFileSync(file,code.join('\n'));
 const r=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:900000,maxBuffer:1<<26,
  env:{...process.env,LEAN_PATH:[dir,process.env.LEAN_PATH].filter(Boolean).join(path.delimiter)}});
 if(r.error)throw r.error;
 assert.equal(r.status,0,(r.stdout+r.stderr).slice(0,1500));
 const got=r.stdout.split(/\r?\n/).filter(l=>l).map(l=>l.startsWith('@')?l.slice(1):l);
 assert.equal(got.length,checks.length);
 const diff=checks.map((c,i)=>[c,got[i]]).filter(([c,g])=>c[0]!==g);
 if(diff.length)throw Error(diff.length+' differenze, prima: atteso '+Q(diff[0][0][0])+', Lean '+Q(diff[0][1])+' in '+diff[0][0][1].slice(0,200));
 const fuel=checks.filter(c=>c[0]==='fuel').length;
 console.log('SignatureJs:',checks.length-fuel,'signatures agree with run in engine.js ('+partial+' partial,',
  allowances.length,'budgets,',boundary,'at model boundaries,',groups,'catalogs),',fuel,'decide fuel errors stay errors');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
