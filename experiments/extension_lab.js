'use strict';
const fs=require('node:fs'),path=require('node:path');
const assert=require('node:assert/strict');
const {agenda}=require('./extension');
const m=require('./modal_lean');
const hash=x=>require('node:crypto').createHash('sha256').update(x).digest('hex');
const tag='MDA-EXTENSION/1';
function requests(a){
  return {
    limits:[a.rows.map(r=>r.pair),m.obstruction,'obstructions','lean-inexpressible'],
    growth:[a.rows.flatMap(r=>r.choice?[r.choice]:[]),m.extension,'extensions','lean-verified'],
    bridges:[a.bridges,m.transport,'transports','lean-verified'],
    arrows:[a.graph?.paths??[],m.transport,'transports','lean-verified'],
    counter:[a.graph?.rejections??[],m.finiteArrow,'finiteArrows','lean-refuted']
  };
}
function campaign(notify=console.log){
  notify('Fase 1 · Ricostruisco i limiti e seleziono nuove formulazioni');
  const a=agenda(),reports={};
  const phase=['Certifico le ostruzioni','Verifico i domini ridotti','Sollevo le leggi a proprietà degli spazi','Dimostro le implicazioni','Controllo i controesempi finiti'];
  return require('./modal_verify').withModal(run=>{
    let n=2;
    for(const [key,[plans,,method,status]] of Object.entries(requests(a))){
      notify('Fase '+n+++' · '+phase.shift());
      const report=run[method](plans);
      reports[key]=report;
      const fail=report.results.find(r=>r.status!==status);
      if(fail)notify('Caso aperto in '+key+' '+(fail.diagnostic??fail.status));
    }
    return {format:tag,agenda:a,reports};
  },{projection:true,transfer:true,exportSources:true});
}
module.exports={campaign,requests};
function classify(a,reports){
  const g=a.graph,checks=requests(a),counts={};
  let complete=!!g&&a.rows.length>0&&g.unknown.length===0;
  for(const [k,[plans,,,status]] of Object.entries(checks)){
    const results=reports[k].results;
    counts[k]=results.filter(t=>t.status===status).length;
    if(counts[k]!==plans.length)complete=false;
  }
  if(a.rows.some(r=>!r.choice||r.direct===undefined||r.normal===undefined))complete=false;
  if(!complete)return {counts,complete:false};
  const n=g.vertices.length,rel=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?true:null));
  for(const [value,list] of [[true,g.paths],[false,g.rejections]])for(const {i,j} of list){
    assert.equal(rel[i][j],null);rel[i][j]=value;
  }
  const ids=g.vertices.map((_,i)=>i);
  for(const i of ids)for(const j of ids){
    assert.notEqual(rel[i][j],null);
    if(rel[i][j])for(const k of ids)if(rel[j][k])assert.equal(rel[i][k],true);
  }
  const classes=[];
  for(const i of ids)if(!classes.some(c=>c.includes(i)))classes.push(ids.filter(j=>rel[i][j]&&rel[j][i]));
  classes.sort((a,b)=>rel[b[0]].filter(Boolean).length-rel[a[0]].filter(Boolean).length);
  return {counts,complete,classes,linear:classes.every(([i],k)=>!k||rel[classes[k-1][0]][i])};
}
function audit(dir){
  const data=JSON.parse(fs.readFileSync(path.join(dir,'ricerca.json'),'utf8'));
  assert.equal(data.format,tag);
  const a=agenda();
  assert.deepEqual(data.agenda,a);
  const batches=new Map(),reports=data.reports;
  for(const [k,[plans,make,,status]] of Object.entries(requests(a))){
    const report=reports[k];
    assert.match(report.version,/^Lean \(version 4\.19\.0,/);
    assert.deepEqual(Object.keys(report.dependencies).sort(),
      'Core Separation Cofinite General Discovery Modal Projection Reindex Masks Families Encoding Extensional Transfer'.split(' ').map(f=>f+'.lean').sort());
    for(const [file,digest] of Object.entries(report.dependencies)){
      assert.equal(hash(fs.readFileSync(path.join(dir,'lean',file))),digest);
      assert.equal(hash(fs.readFileSync(path.join(__dirname,'../studio/lean',file))),digest);
    }
    assert.equal(report.results.length,plans.length);
    for(const [i,t] of report.results.entries()){
      if(['unsupported','limit','unverified'].includes(t.status))continue;
      assert.equal(t.status,status);assert.match(t.batch,/^[0-9a-f]{64}$/);
      assert.ok(Number.isInteger(t.index)&&t.index>=0&&t.index<12);
      const q=make(plans[i],t.index);
      assert.equal(q.right,t.right);assert.deepEqual(q.proof,t.proof);
      assert.deepEqual(q.witness,t.witness);
      assert.ok(t.axioms.every(x=>['Classical.choice','propext','Quot.sound'].includes(x)));
      if(!batches.has(t.batch))batches.set(t.batch,[]);
      batches.get(t.batch)[t.index]=q.source;
    }
  }
  for(const [digest,parts] of batches){
    const src='import Reindex\nimport Transfer\nimport Projection\n'+m.header+parts.join('\n')+'\n';
    assert.equal(hash(src),digest);
    assert.equal(fs.readFileSync(path.join(dir,'lean','Batch'+digest+'.lean'),'utf8'),src);
  }
  return {...classify(a,reports),batches:batches.size};
}
function archive(dir,data){
  const out=fs.mkdtempSync(path.join(dir,'MDA-ricerca-'));
  const root=path.join(out,'lean');fs.mkdirSync(root);
  for(const report of Object.values(data.reports)){
    for(const [f,digest] of Object.entries(report.dependencies)){
      assert.match(f,/^[A-Za-z]+\.lean$/);
      const src=fs.readFileSync(path.join(__dirname,'../studio/lean',f));
      assert.equal(hash(src),digest);fs.writeFileSync(path.join(root,f),src);
    }
    for(const [digest,src] of Object.entries(report.sources)){
      assert.equal(hash(src),digest);
      fs.writeFileSync(path.join(root,'Batch'+digest+'.lean'),src);
    }
    delete report.sources;
  }
  fs.writeFileSync(path.join(out,'ricerca.json'),JSON.stringify(data,null,2));
  const stats=audit(out);
  const html=fs.readFileSync(path.join(__dirname,'extension.html'),'utf8').replace('/*DATA*/',()=>JSON.stringify({...data,stats}).replaceAll('<','\\u003c'));
  fs.writeFileSync(path.join(out,'index.html'),html);
  return out;
}
function run({notify=console.log,dir=process.cwd()}={}){
  const out=archive(dir,campaign(notify));
  notify('Rapporto pronto in '+path.join(out,'index.html'));
  return out;
}
Object.assign(module.exports,{run,archive,audit,classify});
if(require.main===module){
  const k=process.argv.indexOf('--audit');
  if(k>=0)console.log(audit(process.argv[k+1]));
  else run();
}
