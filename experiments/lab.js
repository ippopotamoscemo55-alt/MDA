'use strict';
// Single offline command. No external service, install, or configuration file.
const fs=require('node:fs'),path=require('node:path');
const laws=require('./autonomy'),concepts=require('./concepts'),order=require('./concept_order');
const {createHash}=require('node:crypto');
const hash=x=>createHash('sha256').update(x).digest('hex');
function readConfig(file){
  // Read only the grammar and budgets. In particular never compile any code
  // or accept theorem statuses from an exported browser session.
  if(fs.statSync(file).size>16*1024*1024)throw Error('Esportazione troppo grande');
  const data=JSON.parse(fs.readFileSync(file,'utf8').replace(/^\uFEFF/,''));
  if(!Array.isArray(data)||data[0]?.format!=='MDA-LAWS/1'||!data[0]?.config)
    throw Error('Esportazione MDA attesa');
  return require('./law_search').settings(data[0].config);
}
function run({frontier,instances=false,full=false,dir=process.cwd(),from,config,notify=console.log}={}){
  const cfg=from?readConfig(from):config?require('./law_search').settings(config):null;
  const out=fs.mkdtempSync(path.join(dir,'MDA-ricerca-'));
  const opts={exportSources:true,instances,frontier};
  const proofDir=path.join(out,'lean');
  fs.mkdirSync(proofDir);
  const save=(file,data)=>fs.writeFileSync(path.join(out,file),JSON.stringify(data,null,2));
  function archive(report){
    for(const [key,src] of Object.entries(report.sources??{})){
      if(hash(src)!==key)throw Error('Sorgente alterato');
      fs.writeFileSync(path.join(proofDir,'Batch'+key+'.lean'),src);
    }
    for(const [file,key] of Object.entries(report.dependencies??{})){
      const src=fs.readFileSync(path.join(__dirname,'../studio/lean',file));
      if(hash(src)!==key)throw Error('Dipendenza cambiata durante la verifica');
      fs.writeFileSync(path.join(proofDir,file),src);
    }
    delete report.sources;
  }
  notify('Risultati in '+out);
  notify('Fase 1 · Genero espressioni, cerco ipotesi e verifico i due versi');
  const a=laws.automate(cfg??(full?{cycles:9,budget:110}:{cycles:3,budget:32}),opts);
  archive(a);save('leggi.json',a);
  let b=null,c=null;
  if(a.config.arity===2){
    notify('Fase 2 · Sintetizzo proprietà e cerco caratterizzazioni');
    b=concepts.certify(cfg??(full?{cycles:10,budget:40}:{cycles:4,budget:18}),opts);
    archive(b.formal);archive(b.bridges);save('concetti.json',b);
    notify('Fase 3 · Confronto le proprietà e controllo i conversi');
    c=order.certify(b,cfg?32:full?48:16,opts);
    archive(c.formal);save('rete.json',c);
    notify('Fase 4 · Cerco cammini e ricompilo i corollari');
    c=order.close(c,full?96:24,opts);
    if(c.derived)archive(c.derived);
    save('rete.json',c);
  }
  const page=require('./lab_page').render(a,b,c);
  fs.writeFileSync(path.join(out,'index.html'),page);
  notify('Rapporto pronto in '+path.join(out,'index.html'));
  return out;
}
module.exports={run,readConfig};
if(require.main===module){
  const index=process.argv.indexOf('--from');
  if(index!==-1&&!process.argv[index+1])throw Error('File mancante');
  run({full:process.argv.includes('--full'),from:index!==-1?process.argv[index+1]:null});
}
