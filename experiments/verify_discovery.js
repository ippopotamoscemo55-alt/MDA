'use strict';
// Local CLI only. Never accept Lean text, commands or imported verdicts as input.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const {createHash}=require('node:crypto');
const {generate,header}=require('./discover');
const root=path.resolve(__dirname,'../studio/lean');
const modules=['Core','Separation','Cofinite','General','Discovery','OperatorRules','OperatorTable','OperatorOrder','CoverPoint'];
const hash=x=>createHash('sha256').update(x).digest('hex');
function audit(log,id) {
  const match=log.match(new RegExp("^'Case"+id+"\\.result"+id+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])$",'m'));
  if(!match||log.includes('sorry'))return null;
  const axioms=match[1]?match[1].split(', '):[];
  return axioms.every(a=>['propext','Quot.sound','Classical.choice'].includes(a))?axioms:null;
}
function withVerifier(callback,{countermodels=false,exportSources=false}={}) {
  const prelude=(countermodels?'import Transfer\nimport LocalConnection\n':'')+header;
  const dependenciesToBuild=countermodels?
    [...modules,'Masks','Families','Extensional','Encoding','Transfer','LocalConnection']:modules;
  const refute=require('./counterproof');
  const work=fs.mkdtempSync(path.join(os.tmpdir(),'mda-discovery-'));
  const lean=process.env.LEAN||'lean';
  const dependencies={},cache=new Map(),sources=new Map();
  function invoke(args) {
    const p=spawnSync(lean,args,{cwd:work,env:{...process.env,LEAN_PATH:work},
      timeout:120000,maxBuffer:8*1024*1024,encoding:'utf8'});
    if(p.error)throw p.error;
    return {ok:p.status===0,log:p.stdout+p.stderr};
  }
  try {
    const version=invoke(['--version']).log.trim();
    if(!/^Lean \(version 4\.19\.0,/.test(version))throw Error('Richiesto Lean 4.19.0');
    for(const name of dependenciesToBuild) {
      const file=name+'.lean',source=fs.readFileSync(path.join(root,file));
      dependencies[file]=hash(source);
      fs.writeFileSync(path.join(work,file),source);
      const {ok,log}=invoke(['-o',name+'.olean',file]);
      if(!ok||log.includes('sorry'))throw Error(file+' '+log.slice(0,900));
    }
    function run(questions) {
      if(!Array.isArray(questions))throw Error('Lista di implicazioni attesa');
      const results=[],unique=new Map();
      const stats={proposed:0,compiled:0,batches:0,reused:0};
      for(const {left,right} of questions){
        const q=(countermodels && refute(left,right)) || generate(left,right);
        if(!q){results.push({left,right,status:'unsupported'});continue}
        stats.proposed++;
        const key=hash(prelude+q.source);
        if(cache.has(key)){
          stats.reused++;
          results.push(structuredClone(cache.get(key)));
        }else{
          if(!unique.has(key))unique.set(key,{q,key,slots:[]});
          unique.get(key).slots.push(results.length);
          results.push(null);
        }
      }
      // A failed batch is split. No theorem from a failed compilation is accepted.
      function verify(batch) {
        if(!batch.length)return;
        stats.batches++;
        const generated=batch.map(({q},i)=>(q.witness?refute:generate)(q.left,q.right,i));
        const source=prelude+generated.map(x=>x.source).join('\n')+'\n';
        fs.writeFileSync(path.join(work,'Batch.lean'),source);
        const {ok,log}=invoke(['Batch.lean']);
        const ax=generated.map((_,i)=>audit(log,i));
        const accepted=ok&&ax.every(Boolean);
        if(!accepted&&batch.length>1){
          const k=Math.floor(batch.length/2);
          verify(batch.slice(0,k));verify(batch.slice(k));return;
        }
        if(accepted&&exportSources)sources.set(hash(source),source);
        batch.forEach(({q,key,slots},i)=>{
          const {source:_,...info}=q;
          const result={...info,key,status:accepted?(q.witness?'lean-refuted':'lean-verified'):'unverified'};
          if(accepted){
            result.axioms=ax[i];
            result.batch=hash(source);
            result.index=i;
            cache.set(key,structuredClone(result));
          }else result.diagnostic=log.slice(0,800);
          for(const j of slots)results[j]=structuredClone(result);
        });
      }
      const jobs=[...unique.values()];
      stats.compiled=jobs.length;
      for(let i=0;i<jobs.length;i+=24)verify(jobs.slice(i,i+24));
      const report={version,dependencies:{...dependencies},stats,results};
      if(exportSources)report.sources=Object.fromEntries(results.filter(r=>r.batch)
        .map(r=>[r.batch,sources.get(r.batch)]));
      return report;
    }
    function learn(input,restriction) {
      const {template,candidate,matches,trainingCount}=require('./abstract').propose(input,restriction);
      const result={version,dependencies:{...dependencies},template,trainingCount,
        matches:matches.map(({script,...entry})=>entry),status:'unsupported'};
      if(!candidate?.universal)return result;
      const scripts=matches.filter(m=>m.script);
      const source=[prelude,candidate.source,...scripts.map(m=>m.script),''].join('\n');
      fs.writeFileSync(path.join(work,'Learn.lean'),source);
      const {ok,log}=invoke(['Learn.lean']);
      const axioms=[0,...scripts.map(m=>m.id)].map(i=>audit(log,i));
      if(!ok||!axioms.every(Boolean))
        return {...result,status:'unverified',diagnostic:log.slice(0,1000)};
      return {...result,status:'lean-verified',axioms,batch:hash(source),...(exportSources?{source}:{}),
        verifiedInstances:scripts.map(m=>m.id)};
    }
    return callback(run,learn);
  } finally {fs.rmSync(work,{recursive:true,force:true})}
}
module.exports={withVerifier,audit};
if(require.main===module){
  const input=JSON.parse(fs.readFileSync(0,'utf8'));
  const output=withVerifier(run=>input.campaigns.map(c=>run(c.questions)),{countermodels:input.countermodels===true,exportSources:process.argv.includes('--sources')});
  console.log(JSON.stringify(output,null,2));
}
