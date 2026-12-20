'use strict';
// Local CLI only. Never accept Lean text, commands or imported verdicts as input.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const {createHash}=require('node:crypto');
const {generate,header}=require('./discover');
const root=path.resolve(__dirname,'../studio/lean');
const modules=['Core','Separation','Cofinite','General','Discovery'];
const hash=x=>createHash('sha256').update(x).digest('hex');
function audit(log,id) {
  const match=log.match(new RegExp("^'Case"+id+"\\.result"+id+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])$",'m'));
  if(!match||log.includes('sorry'))return null;
  const axioms=match[1]?match[1].split(', '):[];
  return axioms.every(a=>['propext','Quot.sound','Classical.choice'].includes(a))?axioms:null;
}
function withVerifier(callback) {
  const work=fs.mkdtempSync(path.join(os.tmpdir(),'mda-discovery-'));
  const lean=process.env.LEAN||'lean';
  const dependencies={},cache=new Map();
  function invoke(args) {
    const p=spawnSync(lean,args,{cwd:work,env:{...process.env,LEAN_PATH:work},
      timeout:120000,maxBuffer:8*1024*1024,encoding:'utf8'});
    if(p.error)throw p.error;
    return {ok:p.status===0,log:p.stdout+p.stderr};
  }
  try {
    const version=invoke(['--version']).log.trim();
    if(!/^Lean \(version 4\.19\.0,/.test(version))throw Error('Richiesto Lean 4.19.0');
    for(const name of modules) {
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
        const q=generate(left,right);
        if(!q){results.push({left,right,status:'unsupported'});continue}
        stats.proposed++;
        const key=hash(header+q.source);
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
        const generated=batch.map(({q},i)=>generate(q.left,q.right,i));
        const source=header+generated.map(x=>x.source).join('\n')+'\n';
        fs.writeFileSync(path.join(work,'Batch.lean'),source);
        const {ok,log}=invoke(['Batch.lean']);
        const ax=generated.map((_,i)=>audit(log,i));
        const accepted=ok&&ax.every(Boolean);
        if(!accepted&&batch.length>1){
          const k=Math.floor(batch.length/2);
          verify(batch.slice(0,k));verify(batch.slice(k));return;
        }
        batch.forEach(({q,key,slots},i)=>{
          const {source:_,...info}=q;
          const result={...info,key,status:accepted?'lean-verified':'unverified'};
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
      return {version,dependencies:{...dependencies},stats,results};
    }
    return callback(run);
  } finally {fs.rmSync(work,{recursive:true,force:true})}
}
module.exports={withVerifier,audit};
if(require.main===module){
  const input=JSON.parse(fs.readFileSync(0,'utf8'));
  const output=withVerifier(run=>input.campaigns.map(c=>run(c.questions)));
  console.log(JSON.stringify(output,null,2));
}
