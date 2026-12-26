'use strict';
// Rebuild from questions, never from imported truth labels.
const run=require('./lemma_queue');
const checker=require('../studio/checker')(require('../studio/engine')(require('../studio/spaces.json')));
const symbolic=require('./point_types');
function network(input) {return build(input)}
// The verifier is passed only by the local driver. No JSON field can supply verdicts.
function build({formulas,queries,size=3,exact=true,budget},verify,queue=run) {
  if(!Array.isArray(formulas)||!Array.isArray(queries)) throw Error('Liste attese');
  const profiles=formulas.map(s=>symbolic.profile(s)); // also validates outside the fragment
  const n=formulas.length, ids=Array.from({length:n},(_,i)=>i);
  const questions=queries.map(pair=>{
    if(!Array.isArray(pair)||pair.length!==2||!pair.every(i=>Number.isInteger(i)&&i>=0&&i<n))
      throw Error('Indice non valido');
    return {left:formulas[pair[0]],right:formulas[pair[1]]};
  });
  const campaign=queue({questions,size,exact,budget});
  const formal=verify?.(questions);
  const edges=ids.map(()=>[]), models=[], seen=new Set(), pending=[];
  campaign.roots.forEach((root,k)=>{
    const [a,b]=queries[k];
    const cert=formal?.results[k];
    const yes=cert?.status==='lean-verified'||!!cert?.memory, no=cert?.status==='lean-refuted';
    if((yes&&root.status==='refuted')||(no&&root.status==='proved'))
      throw Error('Disaccordo fra ricerca JS e Lean alla domanda '+k);
    if(yes||root.status==='proved') edges[a].push({to:b,query:k});
    else if(no||root.status==='refuted') {
      const node=campaign.nodes[root.source];
      const pairOnly=no&&['convergent-sequence','cofinite-N'].includes(cert.witness.kind);
      const world=pairOnly?cert.witness:no?{kind:'finite',witness:cert.witness}:
        node.world??{kind:'finite',witness:node.witness};
      const key=JSON.stringify(pairOnly?[world,a,b]:world.witness??world);
      if(seen.has(key)) return;
      seen.add(key);
      const evalAt=world.kind==='finite'?checker.arena(world.witness):null;
      const values=formulas.map((f,i)=>{
        if(pairOnly)return i===a?true:i===b?false:null;
        if(!evalAt) return profiles[i]?.includes(world.mask)??null;
        try {return evalAt(f,{left:500000})}
        catch(e) {
          if(!['Budget di ricontrollo esaurito','Famiglie limitate a tre punti'].includes(e.message)) throw e;
          return null;
        }
      });
      if(values[a]!==true||values[b]!==false) throw Error('Testimone non riproducibile');
      models.push({query:k,world,values});
    } else pending.push(k);
  });
  // BFS gives shortest derivations in number of input implications.
  const paths=ids.map(source=>{
    const row=ids.map(()=>null), queue=[source];
    row[source]=[];
    for(const a of queue) for(const {to,query} of edges[a]) if(row[to]===null){
      row[to]=row[a].concat(query);
      queue.push(to);
    }
    return row;
  });
  const matrix=ids.map(i=>ids.map(j=>{
    const model=models.findIndex(m=>m.values[i]===true&&m.values[j]===false);
    if(paths[i][j]!==null) {
      if(model>=0) throw Error('Conflitto tra prova e modello');
      return {status:'proved',path:paths[i][j]};
    }
    return model>=0?{status:'refuted',model}:{status:'open'};
  }));
  function relation(i,j) {
    const a=matrix[i][j].status,b=matrix[j][i].status;
    if(a==='open'||b==='open') return 'open';
    if(a===b) return a==='proved'?'equivalent':'incomparable';
    return a==='proved'?'stronger':'weaker';
  }
  const classes=[];
  for(const i of ids) {
    const group=classes.find(c=>relation(i,c[0])==='equivalent');
    if(group) group.push(i); else classes.push([i]);
  }
  // Covers of the known order only. Missing proofs can change the diagram.
  const reps=classes.map(c=>c[0]), covers=[];
  const lt=(a,b)=>a!==b&&paths[a][b]!==null;
  for(const a of reps) for(const b of reps)
    if(lt(a,b)&&!reps.some(c=>lt(a,c)&&lt(c,b))) covers.push([a,b]);
  const pairs=[];
  for(const a of ids) for(const b of ids) if(a<b) pairs.push({a,b,relation:relation(a,b)});
  // Estimate the number of open directions settled if the candidate is proved.
  // Never read the answer to score a candidate. Count one representative per class.
  const tried=new Set(queries.map(([a,b])=>[classes.find(c=>c.includes(a))[0],
    classes.find(c=>c.includes(b))[0]].join(',')));
  const agenda=[];
  for(const a of reps) for(const b of reps) {
    if(matrix[a][b].status!=='open'||tried.has([a,b].join(','))) continue;
    const upstream=ids.filter(i=>paths[i][a]!==null);
    const downstream=ids.filter(j=>paths[b][j]!==null);
    let gain=0;
    for(const i of upstream) for(const j of downstream)
      if(matrix[i][j].status==='open') gain++;
    agenda.push({a,b,gain,reverseKnown:matrix[b][a].status!=='open'});
  }
  agenda.sort((x,y)=>y.gain-x.gain||Number(y.reverseKnown)-Number(x.reverseKnown));
  // Mark only direct checks. Neither path composition nor witness reuse is
  // a Lean theorem about a new pair until checked separately.
  if(formal)formal.results.forEach((result,k)=>{
    const [a,b]=queries[k];
    if(result.memory)matrix[a][b].memoryQuery=k;
    if(!['lean-refuted','lean-verified'].includes(result.status))return;
    matrix[a][b].leanQuery=k;
  });
  return {formulas,queries,campaign,models,matrix,classes,covers,pairs,pending,agenda,
    ...(formal?{formal}:{})};
}
// Budget is global. FIFO guarantees that appending a question preserves the
// existing prefix of attempted nodes. Earlier work is replayed on each round.
function cost({campaign,models}) {
  const {evaluations=0,hits=0,abstractRuns=0}=campaign.cardinality?.stats??{};
  return {nodes:campaign.trace.length,evaluations,hits,abstractRuns,
    scans:campaign.nodes.reduce((sum,n)=>sum+(n.checked??0)+(n.skipped??0),0),
    modelValues:models.reduce((sum,m)=>sum+m.values.length,0)};
}
function explore(input) {
  const {rounds=0}=input;
  if(!Number.isSafeInteger(rounds)||rounds<0) throw Error('Numero di passi non valido');
  let result=network(input);
  const history=[], initialWork=cost(result), work={...initialWork};
  while(history.length<rounds && result.agenda.length && result.campaign.trace.length<input.budget) {
    const next=result.agenda[0];
    const queries=result.queries.concat([[next.a,next.b]]);
    result=network({...input,queries});
    const step=cost(result);
    for(const key of Object.keys(work)) work[key]+=step[key];
    history.push({...next,work:step,status:result.matrix[next.a][next.b].status});
  }
  return {...result,history,initialWork,work};
}
module.exports=network;
module.exports.session=function(reuse=true){
  const q=run.session(reuse);
  return {build:input=>build(input,undefined,q.run),stats:q.stats};
};
// A private verifier for an entire adaptive experiment. Only append
// questions. Never import a report or use positions as proof identities.
module.exports.withFeedback=function(callback){
  return require('./verify_discovery').withVerifier((verify,learn)=>callback((limit,reuse,book)=>{
    if(!Number.isSafeInteger(limit)||limit<1||limit>80)throw Error('Limite Lean non valido');
    const q=run.session(reuse), results=[], batches=[], replays=[];
    let meta;
    function observe(questions,flush){
      if(questions.length<results.length)throw Error('Prefisso accorciato');
      for(const [i,r] of results.entries()){
        if(r.left!==questions[i].left||r.right!==questions[i].right)
          throw Error('Prefisso modificato');
      }
      const next=questions.slice(results.length,limit);
      if(flush&&next.length){
        const {version,dependencies,stats,results:checked}=verify(next);
        if(checked.length!==next.length||checked.some((r,i)=>
          r.left!==next[i].left||r.right!==next[i].right))throw Error('Risposta Lean incoerente');
        meta={version,dependencies};
        batches.push({start:results.length,count:checked.length,stats});
        if(book){
          const pending=checked.filter(r=>['unverified','unsupported'].includes(r.status));
          const targets=[...new Set(pending.map(r=>r.right))];
          if(targets.length){
            const replay=require('./memory').instantiate(book,targets,verify,learn);
            for(const r of pending){
              const index=targets.indexOf(r.right),target=replay.targets[index];
              if(target.source!==r.right)throw Error('Istanza di memoria diversa dalla conclusione');
              if(target.status==='lean-verified')r.memory={replay:replays.length,index};
            }
            replays.push(replay);
          }
        }
        results.push(...checked);
      }
      return structuredClone({...meta,results,batches,...(book?{replays}:{})});
    }
    return {build:(input,flush=false)=>build(input,qs=>observe(qs,flush),q.run),stats:q.stats};
  }),{countermodels:true});
};
module.exports.explore=explore;
// Formal mode checks the explicit queries, independently of the JS node budget.
// To bound the formal work require a separate limit for every campaign.
function certify(campaigns) {
  for(const c of campaigns){
    if(!Number.isSafeInteger(c.leanBudget)||c.leanBudget<c.queries.length)
      throw Error('leanBudget deve coprire tutte le domande esplicite');
    if(c.rounds)throw Error('Per la verifica usare le domande esplicite dopo explore');
  }
  return require('./verify_discovery').withVerifier(
    verify=>campaigns.map(c=>build(c,verify)),{countermodels:true});
}
module.exports.certify=certify;
if(require.main===module){
  const input=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
  const output=process.argv.includes('--lean')?certify(input.campaigns):explore(input);
  console.log(JSON.stringify(output,null,2));
}
