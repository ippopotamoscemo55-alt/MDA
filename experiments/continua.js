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
function resume(root,jobs){
  const done=new Set(),known=new Map(),reports=[];
  for(const ent of fs.readdirSync(root,{withFileTypes:true})){
    if(!ent.isDirectory()||!/^MDA-ricerca-[a-zA-Z0-9_-]+$/.test(ent.name))continue;
    const dir=path.join(root,ent.name),file=path.join(dir,marker);
    if(!fs.existsSync(file))continue;
    const m=JSON.parse(fs.readFileSync(file,'utf8'));
    const bytes=fs.readFileSync(path.join(dir,'leggi.json'));
    if(m.hash!==hash(bytes))throw Error('Registro modificato in '+dir);
    const data=JSON.parse(bytes);
    const job=jobs.find(j=>j.key===m.key);
    if(!job||data.mode!=='lean'||Object.entries(job.config).some(([k,v])=>JSON.stringify(data.config[k])!==JSON.stringify(v)))
      throw Error('Configurazione discordante in '+dir);
    audit(dir);
    for(const r of data.evidence){
      if(!['lean-verified','lean-refuted'].includes(r.status))continue;
      if(known.has(r.right)&&known.get(r.right)!==r.status)throw Error('Esiti discordanti');
      known.set(r.right,r.status);
    }
    done.add(m.key);reports.push(ent.name);
  }
  return {known,done,reports};
}
function run({root=path.join(process.cwd(),'MDA-ricerca-automatica'),jobs=queue(),max=jobs.length,notify=console.log}={}){
  fs.mkdirSync(root,{recursive:true});
  notify('Archivio in '+root);
  for(let i=0;i<=max;i++){
    const {known,done}=resume(root,jobs);
    const j=choose(jobs,done,known);
    const proofs=[...known.values()].filter(s=>s==='lean-verified').length;
    notify(done.size+' campagne concluse · '+proofs+' prove e '+(known.size-proofs)+' confutazioni distinte');
    if(!j||i===max){
      notify(j?'Pausa al limite richiesto.':'Coda esaurita per questa grammatica.');return;
    }
    notify('Prossima campagna · '+j.config.operators.join(', ')+' · '+j.expected+' nuovi enunciati previsti');
    const out=require('./lab').run({dir:root,config:j.config,notify,instances:true});
    const result=audit(out);
    if(!(result.counts['lean-verified']||result.counts['lean-refuted']))throw Error('Nessuna verifica Lean conclusa');
    const bytes=fs.readFileSync(path.join(out,'leggi.json'));
    const temp=path.join(out,marker+'.tmp');
    fs.writeFileSync(temp,JSON.stringify({key:j.key,hash:hash(bytes),result},null,2),{flag:'wx'});
    fs.renameSync(temp,path.join(out,marker));
  }
}
module.exports={queue,choose,resume,run};
if(require.main===module){
  try{os.setPriority(0,os.constants.priority.PRIORITY_BELOW_NORMAL)}catch{console.log('Priorità standard')}
  run();
}
