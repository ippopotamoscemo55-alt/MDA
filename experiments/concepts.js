'use strict';
// Generate properties and tests independently. A finite profile is used to
// pair proposals only. No fixed list of mathematical predicates or examples.
const e=require('../studio/engine')(require('../studio/spaces.json'));
const {settings,grammar,profile,substitute}=require('./law_search');
const {solve}=require('./modal');
const show=e.print;
function words(ops,depth){
  let layer=['A'],all=layer;
  for(let i=0;i<depth;i++){
    layer=layer.flatMap(t=>ops.filter(x=>['neg','int','cl'].includes(x)&&x!==t[0]).map(x=>[x,t]));
    all=all.concat(layer);
  }
  return all;
}
function propose(input){
  const c=settings(input);
  if(c.arity!==2)throw Error('La ricerca di proprietà usa due variabili');
  const alphabet=words(c.operators,c.depth);
  const rows=[],slices=[];
  for(const m of e.models.filter(m=>m.X.length<=3)){
    for(let a=0;a<(1<<m.X.length);a++){
      const start=rows.length;
      for(let b=0;b<(1<<m.X.length);b++)rows.push({m,a,b});
      slices.push({start,end:rows.length,m,a});
    }
  }
  const bank=new Map();
  function store(t,values){
    const key=values.map(Number).join('');
    if(!key.includes('0')||!key.includes('1'))return;
    if(!bank.has(key))bank.set(key,[]);
    bank.get(key).push(t);
  }
  const vectors=alphabet.map(t=>slices.map(({m,a})=>profile(t,m,[a])));
  for(const [i,t] of alphabet.entries()){
    for(const [op,k] of [['open','O'],['closed','C']])
      store([op,t],slices.map(({m},j)=>m[k].includes(vectors[i][j])));
    for(const [k,u] of alphabet.entries())if(k!==i){
      store(['sub',t,u],vectors[i].map((v,j)=>!(v&~vectors[k][j])));
      if(i<k)store(['same',t,u],vectors[i].map((v,j)=>v===vectors[k][j]));
    }
  }
  for(const group of bank.values())group.sort((a,b)=>show(a).length-show(b).length);
  // Collapse term profiles to representatives before forming pairs. This is
  // a heuristic for scheduling only. Never assert equality of representatives.
  const terms=new Map();
  for(const {term} of grammar(c)){
    const vals=Uint8Array.from(rows,({m,a,b})=>profile(term,m,[a,b]));
    const key=vals.join(',');
    if(!terms.has(key))terms.set(key,{term,vals});
  }
  const groups=new Map();
  for(const {term:l,vals:x} of terms.values())for(const {term:r,vals:y} of terms.values()){
    if(l===r||l[0]===r[0])continue;
    let key='',sensitive=false;
    for(const {start,end} of slices){
      let fail=false,pass=false;
      for(let i=start;i<end;i++){
        if(x[i]&~y[i])fail=true;else pass=true;
      }
      sensitive ||= fail&&pass;
      key+=fail?'0':'1';
    }
    if(!sensitive||!bank.has(key))continue;
    if(!groups.has(key))groups.set(key,{predicates:bank.get(key),pairs:[]});
    groups.get(key).pairs.push([l,r]);
  }
  const out=[...groups.values()];
  for(const g of out)g.pairs.sort(([l,r],[x,y])=>
    show(l).length+show(r).length-show(x).length-show(y).length);
  // First try to understand unfamiliar profiles; simpler definitions first.
  out.sort((g,h)=>Number(show(g.predicates[0]).length<=10)-Number(show(h.predicates[0]).length<=10)||
    show(g.predicates[0]).length-show(h.predicates[0]).length);
  return {properties:bank.size,terms:terms.size,worlds:rows.length,groups:out};
}
const all=(x,t)=>['all',x,'S',t];
function candidates(c){
  const terms=words(c.operators,2);
  if(c.operators.includes('neg'))for(const op of ['meet','join'])
    if(c.operators.includes(op))terms.push([op,'A',['neg','A']]);
  return terms;
}
function find(pred,[l,r],fillers){
  const test=['sub',l,r];
  const claim=show(all('A',['iff',pred,all('B',test)]));
  const forward=show(all('A',all('B',['imp',pred,test])));
  const suff=solve(forward);
  if(suff.status!=='proof')return {claim,forward,reject:suff.status};
  const instances=fillers.map(t=>substitute(test,['A',t]));
  const attempts=[];
  function tryArgs(ids){
    const hyp=ids.map(i=>instances[i]).reduce((a,b)=>['and',a,b]);
    const converse=show(all('A',['imp',hyp,pred]));
    const probe=solve(converse);
    attempts.push({ids,status:probe.status});
    if(probe.status==='proof')return {claim,forward,converse,args:ids.map(i=>fillers[i]),attempts,projected:true};
  }
  for(let i=0;i<fillers.length;i++){
    const plan=tryArgs([i]);if(plan)return plan;
  }
  for(let i=0;i<fillers.length;i++)for(let j=i+1;j<fillers.length;j++){
    const plan=tryArgs([i,j]);if(plan)return plan;
  }
  return {claim,forward,reject:'missing-converse',attempts};
}
module.exports={propose,candidates,find};

// For each profile try diverse tests. The selection sees no accepted labels.
// Replay every equivalence from its concrete forward and reverse proof terms.
function synthesize(input={},run){
  const c=settings(input);
  const {properties,terms,worlds,groups}=propose(c),fillers=candidates(c);
  const history=[],plans=[],links=[];
  const max=Math.min(c.budget,c.cycles*3);
  const seen=new Set();
  for(let round=0;round<2;round++)for(const g of groups){
    if(plans.length>=max)break;
    const predicate=g.predicates[0];
    const earlier=plans.find(p=>p.predicate===show(predicate));
    if(round===1&&!earlier)continue;
    for(const pair of g.pairs.slice(0,6)){
      const id=show([predicate,...pair]);
      if(seen.has(id))continue;
      seen.add(id);
      const plan=find(predicate,pair,fillers);
      history.push({predicate:show(predicate),claim:plan.claim,tried:plan.attempts?.length??0,reject:plan.reject});
      if(!plan.converse)continue;
      plans.push({predicate:show(predicate),plan});
      break;
    }
  }
  const report={format:'MDA-CONCEPT/1',mode:run?'lean':'exploration',config:c,properties,terms,
    worlds,profiles:groups.length,history,plans,links};
  if(!run)return report;
  const result=run.characterizations(plans.map(p=>p.plan));
  const proved=new Map();
  for(const [i,t] of plans.entries()){
    const r=result.results[i];
    if(r.right!==t.plan.claim)throw Error('Enunciato non corrispondente');
    if(r.status!=='lean-verified')continue;
    if(proved.has(t.predicate)&&plans.length+links.length<c.budget){
      links.push([proved.get(t.predicate),i]);
    }else proved.set(t.predicate,i);
  }
  report.formal=result;
  report.bridges=run.bridges(links.map(ids=>ids.map(i=>plans[i].plan)));
  return report;
}
module.exports.synthesize=input=>synthesize(input);
module.exports.certify=(input,options)=>require('./modal_verify').withModal(run=>synthesize(input,run),options);
if(require.main===module){
  const input=process.argv.includes('--config')?JSON.parse(require('node:fs').readFileSync(0,'utf8').replace(/^\uFEFF/,'')):{};
  const r=process.argv.includes('--explore')?synthesize(input):
    module.exports.certify(input,{exportSources:process.argv.includes('--sources')});
  console.log(JSON.stringify(r,null,2));
}
