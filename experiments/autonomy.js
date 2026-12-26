'use strict';
// An experiment starts with syntax and resource limits only. Labels, proofs,
// example laws and desired conclusions are not accepted as configuration.
const search=require('./law_search');
const {solve}=require('./modal');
const e=require('../studio/engine')([]);
const predicted={proof:'proposed',model:'candidate-countermodel',limit:'limit',unsupported:'unsupported'};
function forecast(s){
  const t=solve(s);
  return {right:s,status:predicted[t.status],proof:t,...(t.witness?{witness:t.witness}:{})};
}
function bridgeText(p,q){
  const f=e.parse(p.claim),g=e.parse(q.claim);
  return e.print(['all','A','S',['iff',f[3][2],g[3][2]]]);
}
function explore(input,verify,frontier){
  const config=search.settings(input),{terms,pairs}=frontier??search.agenda(config);
  const history=[],evidence=[],laws=[],bridges=[],index=new Map(),catalog=new Map();
  const report={format:'MDA-LAWS/1',mode:verify?'lean':'exploration',config,
    terms,pairs:pairs.length,history,evidence,laws,bridges};
  const positive=verify?'lean-verified':'proposed',negative=verify?'lean-refuted':'candidate-countermodel';
  function submit(jobs,kind='direct'){
    const next=new Map();
    for(const job of jobs){
      if(index.has(job.right)||next.has(job.right))continue;
      if(evidence.length+next.size>=config.budget)break;
      next.set(job.right,job);
    }
    const work=[...next.values()];
    if(!work.length)return;
    let results;
    if(verify){
      const formal=kind==='direct'?verify(work.map(x=>x.right)):
        verify[kind](work.map(x=>x.plan));
      report.version=formal.version;report.dependencies=formal.dependencies;
      if(formal.sources)report.sources={...report.sources,...formal.sources};
      report.batches=(report.batches??0)+formal.stats.batches;
      results=formal.results;
    }else results=work.map(x=>kind==='direct'?forecast(x.right):
      {right:x.right,status:'proposed',proof:{method:kind}});
    if(results.length!==work.length)throw Error('Rapporto incompleto');
    results.forEach((v,i)=>{
      const job=work[i];
      if(v.right!==undefined&&v.right!==job.right)throw Error('Obiettivo disallineato');
      if(!v.right&&v.status!=='unsupported')throw Error('Obiettivo assente');
      const id=evidence.length;
      index.set(job.right,id);
      evidence.push({...v,right:job.right,id,kind,cycle:history.length});
    });
  }
  while(history.length<config.cycles&&pairs.length&&evidence.length<config.budget){
    const {pair,rank}=search.select(pairs,history);
    pairs.splice(pairs.indexOf(pair),1);
    const step={pair,rank,questions:[],characterizations:[],bridges:[],failedConverse:[]};
    const base='S'.repeat(config.arity);
    let frontier=[0,1].map(d=>({d,domains:base}));
    const endpoints=d=>d?[pair.right,pair.left]:[pair.left,pair.right];
    const goal=(d,domains)=>search.formula(domains,...endpoints(d));
    const plans=[];
    while(frontier.length&&evidence.length<config.budget){
      const level=frontier;
      frontier=[];
      submit(level.map(({d,domains})=>({right:goal(d,domains)})));
      for(const {d,domains} of level){
        const id=index.get(goal(d,domains));
        if(id===undefined)continue;
        const result=evidence[id];
        const parents=search.parents(domains).map(k=>index.get(goal(d,k)));
        if(parents.some(i=>evidence[i]?.status!==negative))throw Error('Restrizione senza confutazioni');
        step.questions.push({d,domains,id,parents});
        if(result.status===negative){
          for(const k of search.children(domains)){
            if(frontier.some(t=>t.d===d&&t.domains===k))continue;
            if(search.parents(k).every(p=>evidence[index.get(goal(d,p))]?.status===negative))
              frontier.push({d,domains:k});
          }
        }
        if(result.status!==positive||parents.length!==1)continue;
        const plan=search.characterize(...endpoints(d),domains,config.operators);
        if(!plan.converse){
          step.failedConverse.push({id,tried:plan.attempts.length});continue;
        }
        plans.push({plan,right:plan.claim,id});
      }
    }
    submit(plans,'characterizations');
    for(const {plan,right,id} of plans){
      const key=index.get(right);
      if(evidence[key]?.status!==positive||catalog.has(right))continue;
      const predicate=e.print(e.parse(right)[3][1]);
      const old=laws.find(v=>v.predicate===predicate);
      const law={id:key,from:id,predicate,plan};
      laws.push(law);catalog.set(right,law);step.characterizations.push(key);
      if(old){
        const goal=bridgeText(old.plan,plan);
        submit([{right:goal,plan:[old.plan,plan]}],'bridges');
        const b=index.get(goal);
        if(evidence[b]?.status===positive){
          bridges.push({id:b,via:[old.id,key]});step.bridges.push(b);
        }
      }
    }
    history.push(step);
  }
  report.stop=evidence.length>=config.budget?'budget':!pairs.length?'exhausted':'cycles';
  report.counts=evidence.reduce((a,t)=>(a[t.status]=(a[t.status]??0)+1,a),{});
  return report;
}
function automate(input,options){
  const config=search.settings(input);
  return require('./modal_verify').withModal(run=>{
    if(!options?.instances)return explore(config,run,options?.frontier);
    const matcher=require('./instances'),bank=matcher.catalogue();
    const routed=Object.assign(targets=>matcher.route(targets,run,bank),run);
    return explore(config,routed,options.frontier);
  },options);
}
module.exports={explore:input=>explore(input),automate};
if(require.main===module){
  const input=process.argv.includes('--config')?
    JSON.parse(require('node:fs').readFileSync(0,'utf8').replace(/^\uFEFF/,'')):{};
  const output=process.argv.includes('--explore')?explore(input):
    automate(input,{exportSources:process.argv.includes('--sources')});
  console.log(JSON.stringify(output,null,2));
}
