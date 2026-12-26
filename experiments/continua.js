'use strict';
// Local finite research queue. Reports are read as data, never executed.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {explore}=require('./autonomy'),audit=require('./audit_lab');
const {createHash}=require('node:crypto');
const hash=x=>createHash('sha256').update(x).digest('hex');
const marker='completata.json';
function queue(){
  const jobs=[];
  for(const binary of [['meet'],['join'],['meet','join']])
    for(const unary of [['int'],['cl'],['neg'],['int','cl'],['neg','int','cl']]){
      const config={arity:3,depth:3,operators:[...unary,...binary],cycles:4,budget:64};
      const forecast=explore(config).evidence;
      jobs.push({config,forecast,key:hash(JSON.stringify(config))});
    }
  return jobs;
}
function choose(jobs,done,known){
  let best;
  for(const j of jobs){
    if(done.has(j.key))continue;
    const fresh=j.forecast.filter(x=>!known.has(x.right)&&['proposed','candidate-countermodel'].includes(x.status));
    const score=fresh.length+fresh.filter(x=>x.status==='proposed').length;
    if(score>0&&(!best||score>best.score))best={...j,score,expected:fresh.length};
  }
  return best;
}
// The first queue samples only a few pairs from each grammar. Keep the
// actual visited pair IDs, not the forecast or the entire candidate page.
function expandedConfig(depth){
  return require('./law_search').settings({arity:3,depth,cycles:4,budget:64});
}
function stamp(data){
  return 'pairs-v1-'+hash(JSON.stringify([data.config,data.history.map(s=>s.pair.id)]));
}
function nextPage(visited,cache=new Map()){
  for(const depth of [3,4]){
    const config=expandedConfig(depth);
    if(!cache.has(depth))cache.set(depth,require('./law_search').agenda(config));
    const {terms,pairs}=cache.get(depth);
    const fresh=pairs.filter(p=>!visited.has(p.id));
    if(!fresh.length)continue;
    return {config,frontier:{terms,pairs:fresh},count:fresh.length};
  }
}
function remember(data,known,visited){
  for(const r of data.evidence){
    if(!['lean-verified','lean-refuted'].includes(r.status))continue;
    if(known.has(r.right)&&known.get(r.right)!==r.status)throw Error('Esiti discordanti');
    known.set(r.right,r.status);
  }
  for(const step of data.history)visited.add(step.pair.id);
}
function resume(root,jobs){
  const done=new Set(),known=new Map(),reports=[],visited=new Set();
  for(const ent of fs.readdirSync(root,{withFileTypes:true})){
    if(!ent.isDirectory()||!/^MDA-ricerca-[a-zA-Z0-9_-]+$/.test(ent.name))continue;
    const dir=path.join(root,ent.name),file=path.join(dir,marker);
    if(!fs.existsSync(file))continue;
    const m=JSON.parse(fs.readFileSync(file,'utf8'));
    const bytes=fs.readFileSync(path.join(dir,'leggi.json'));
    if(m.hash!==hash(bytes))throw Error('Registro modificato in '+dir);
    const data=JSON.parse(bytes);
    let job=jobs.find(j=>j.key===m.key);
    if(!job&&[3,4].includes(data.config.depth)&&data.history.length&&stamp(data)===m.key)
      job={config:expandedConfig(data.config.depth)};
    if(!job||data.mode!=='lean'||Object.entries(job.config).some(([k,v])=>JSON.stringify(data.config[k])!==JSON.stringify(v)))
      throw Error('Configurazione discordante in '+dir);
    audit(dir);
    remember(data,known,visited);
    done.add(m.key);reports.push(ent.name);
  }
  return {known,done,reports,visited};
}
function run({root=path.join(process.cwd(),'MDA-ricerca-automatica'),jobs=queue(),max=jobs.length+12,notify=console.log}={}){
  fs.mkdirSync(root,{recursive:true});
  notify('Archivio in '+root);
  const cache=new Map();
  const {known,done,visited}=resume(root,jobs);
  for(let i=0;i<=max;i++){
    const j=choose(jobs,done,known)??nextPage(visited,cache);
    const proofs=[...known.values()].filter(s=>s==='lean-verified').length;
    notify(done.size+' campagne concluse · '+proofs+' prove e '+(known.size-proofs)+' confutazioni distinte');
    if(!j||i===max){
      notify(j?'Pausa dopo '+max+' campagne. Per riprendere esegui node experiments/continua.js':'Tutte le coppie previste fino alla profondità 4 sono state visitate.');return;
    }
    if(fs.statfsSync){
      const disk=fs.statfsSync(root);
      if(disk.bavail*disk.bsize<1024**3){notify('Pausa. Meno di 1 GiB disponibile.');return}
    }
    if(j.frontier)notify('Nuove coppie · profondità '+j.config.depth+' · '+j.count+' ancora da esplorare');
    else notify('Prossima campagna · '+j.config.operators.join(', ')+' · '+j.expected+' nuovi enunciati previsti');
    const out=require('./lab').run({dir:root,config:j.config,notify,instances:true,frontier:j.frontier});
    const result=audit(out);
    if(!(result.counts['lean-verified']||result.counts['lean-refuted']))throw Error('Nessuna verifica Lean conclusa');
    const bytes=fs.readFileSync(path.join(out,'leggi.json'));
    const data=JSON.parse(bytes),key=j.key??stamp(data);
    if(!data.history.length||done.has(key))throw Error('Nessun avanzamento');
    remember(data,known,visited);done.add(key);
    const temp=path.join(out,marker+'.tmp');
    fs.writeFileSync(temp,JSON.stringify({key,hash:hash(bytes),result},null,2),{flag:'wx'});
    fs.renameSync(temp,path.join(out,marker));
  }
}
module.exports={queue,choose,resume,run,nextPage,stamp};
if(require.main===module){
  try{os.setPriority(0,os.constants.priority.PRIORITY_BELOW_NORMAL)}catch{console.log('Priorità standard')}
  run(process.argv.includes('--continuo')?{max:Infinity}:{});
}
