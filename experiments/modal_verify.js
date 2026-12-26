'use strict';
// Compile only locally generated sources. The JavaScript result is a search
// hint. Only an endpoint-bound theorem in a successful Lean batch is accepted.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const hash=x=>require('node:crypto').createHash('sha256').update(x).digest('hex');
const {emit,header:baseHeader,synthesis,obstruction,characterize,bridge,pathProof}=require('./modal_lean'),{solve}=require('./modal');
const root=path.resolve(__dirname,'../studio/lean');
const modules=['Core','Separation','Cofinite','General','Discovery','Modal'];
function audit(log,index){
  const found=log.match(new RegExp("^'Case"+index+"\\.result"+index+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])$",'m'));
  if(!found||log.includes('sorry'))return null;
  const axioms=found[1]?found[1].split(', '):[];
  return axioms.every(a=>['propext','Quot.sound','Classical.choice'].includes(a))?axioms:null;
}
function withModal(callback,{exportSources=false,projection=false,instances=false,transfer=false}={}){
  const header=(instances?'import ParallelSubst\n':'')+(transfer?'import Reindex\nimport Transfer\n':'')+(projection?'import Projection\n':'')+baseHeader;
  const work=fs.mkdtempSync(path.join(os.tmpdir(),'mda-modal-'));
  const invoke=args=>{
    const p=spawnSync(process.env.LEAN||'lean',args,{cwd:work,env:{...process.env,LEAN_PATH:work},
      timeout:120000,encoding:'utf8',maxBuffer:12*1024*1024});
    if(p.error&&p.error.code!=='ETIMEDOUT')throw p.error;
    return {ok:p.status===0,log:p.stdout+p.stderr+(p.error?.message??'')};
  };
  try{
    const version=invoke(['--version']).log.trim(),dependencies={},cache=new Map(),sources={};
    if(!/^Lean \(version 4\.19\.0,/.test(version))throw Error('Richiesto Lean 4.19.0');
    const extra=transfer?['Reindex','Masks','Families','Encoding','Extensional','Transfer']:[];
    for(const name of [...modules,...(instances?['Substitution','ParallelSubst']:[]),...(projection?['Projection']:[]),...extra]){
      const file=name+'.lean',source=fs.readFileSync(path.join(root,file));
      dependencies[file]=hash(source);
      fs.writeFileSync(path.join(work,file),source);
      const {ok,log}=invoke(['-o',name+'.olean',file]);
      if(!ok||log.includes('sorry'))throw Error(file+' '+log.slice(0,1000));
    }
    function batchRun(targets,make){
      if(!Array.isArray(targets)||targets.length>512||(make===emit&&targets.some(t=>typeof t!=='string')))
        throw Error('Attesa lista di al massimo 512 formule');
      const results=[],jobs=new Map(),stats={reused:0,batches:0};
      for(const source of targets){
        const q=make(source);
        if(!q){
          if(make!==emit){results.push({status:'unsupported'});continue}
          const trial=solve(source);
          results.push({right:source,status:trial.status==='unsupported'?'unsupported':'limit',stats:trial.stats});
          continue;
        }
        const key=hash(header+q.source);
        if(cache.has(key)){
          stats.reused++;results.push(structuredClone(cache.get(key)));continue;
        }
        if(!jobs.has(key))jobs.set(key,{key,right:q.right,source,ids:[]});
        jobs.get(key).ids.push(results.length);results.push(null);
      }
      function check(batch){
        if(!batch.length)return;
        const qs=batch.map(({source},i)=>make(source,i));
        const text=header+qs.map(q=>q.source).join('\n')+'\n';
        stats.batches++;
        fs.writeFileSync(path.join(work,'Batch.lean'),text);
        const {ok,log}=invoke(['Batch.lean']);
        const ax=batch.map((_,i)=>audit(log,i));
        const accepted=ok&&ax.every(Boolean);
        if(!accepted&&batch.length>1){
          const mid=Math.floor(batch.length/2);
          check(batch.slice(0,mid));check(batch.slice(mid));return;
        }
        if(accepted&&exportSources)sources[hash(text)]=text;
        batch.forEach(({key,ids,right},i)=>{
          const {source,...q}=qs[i];
          if(q.right!==right)throw Error('Obiettivo cambiato');
          const result=accepted?{...q,status:make===obstruction?'lean-inexpressible':q.witness?'lean-refuted':'lean-verified',
            batch:hash(text),index:i,axioms:ax[i]}:{right,status:'unverified',diagnostic:log.slice(Math.max(0,log.indexOf('error:')-40)).slice(0,1800)};
          if(accepted)cache.set(key,structuredClone(result));
          for(const j of ids)results[j]=structuredClone(result);
        });
      }
      const pending=[...jobs.values()];
      for(let i=0;i<pending.length;i+=12)check(pending.slice(i,i+12));
      const report={version,dependencies:{...dependencies},results,stats};
      if(exportSources)report.sources=Object.fromEntries(results.filter(r=>r.batch).map(r=>[r.batch,sources[r.batch]]));
      return report;
    }
    const run=targets=>batchRun(targets,emit);
    run.characterizations=plans=>batchRun(plans,characterize);
    run.bridges=plans=>batchRun(plans,bridge);
    run.paths=plans=>batchRun(plans,pathProof);
    run.synthesis=plans=>batchRun(plans,synthesis);
    run.retrySynthesis=plans=>batchRun(plans,require('./modal_lean').retrySynthesis);
    if(projection)run.obstructions=plans=>batchRun(plans,obstruction);
    run.extensions=plans=>batchRun(plans,require('./modal_lean').extension);
    run.transports=plans=>batchRun(plans,require('./modal_lean').transport);
    if(transfer)run.finiteArrows=plans=>batchRun(plans,require('./modal_lean').finiteArrow);
    if(instances)run.instances=plans=>batchRun(plans,require('./instances').instance);
    return callback(run);
  }finally{fs.rmSync(work,{force:true,recursive:true})}
}
module.exports={withModal,audit};
if(require.main===module){
  const targets=JSON.parse(fs.readFileSync(0,'utf8').replace(/^\uFEFF/,''));
  console.log(JSON.stringify(withModal(run=>run(targets),{exportSources:process.argv.includes('--sources')}),null,2));
}
