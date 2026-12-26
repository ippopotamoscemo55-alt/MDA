'use strict';
// A single definition is enough. Never load a labelled graph, proof or command.
const fs=require('node:fs'),path=require('node:path');
const {createHash}=require('node:crypto');
const network=require('./network');
const engine=require('../studio/engine')(require('../studio/spaces.json'));
const corpus=require('../studio/corpus.json');
const digest=x=>createHash('sha256').update(JSON.stringify(x)).digest('hex');
const version='MDA-Auto/1';
const files=['autopilot.js','network.js','lemma_queue.js','point_types.js',
  '../studio/engine.js','../studio/checker.js','../studio/research.js',
  '../studio/spaces.json','../studio/corpus.json'];
const revision=digest(files.map(file=>fs.readFileSync(path.join(__dirname,file),'utf8')));
const defaults={cycles:3,width:8,questions:4,budget:40,size:3,reuse:true};
function config(input){
  if(!input||typeof input!=='object'||Array.isArray(input))throw Error('Configurazione mancante');
  const keys=['source','root',...Object.keys(defaults)];
  if(Object.keys(input).some(k=>!keys.includes(k)))throw Error('Campo non ammesso');
  if(Object.hasOwn(input,'source')===Object.hasOwn(input,'root'))throw Error('Indicare source oppure root');
  const c={...defaults,...input};
  for(const [k,min,max] of [['cycles',1,8],['width',2,12],['questions',1,10],['budget',0,300],['size',1,3]]){
    if(!Number.isSafeInteger(c[k])||c[k]<min||c[k]>max)throw Error('Limite non valido: '+k);
  }
  if(typeof c.reuse!=='boolean')throw Error('reuse deve essere booleano');
  const source=Object.hasOwn(c,'root')?corpus.find(r=>r.id===c.root)?.formula:c.source;
  if(typeof source!=='string')throw Error('Definizione assente o sconosciuta');
  return {c,source:engine.print(engine.validate(engine.parse(source)))};
}

// Profiles are used only for choosing work. They never decide a theorem.
const variable=bits=>bits.includes('1')&&bits.includes('0');
function compare(a,b){
  for(let i=0;i<a.rank.length;i++)if(a.rank[i]!==b.rank[i])return b.rank[i]-a.rank[i];
  return a.id-b.id;
}
function choose(nodes,graph,expanded){
  const seen=new Set([...expanded].map(i=>nodes[i].bits));
  return nodes.filter(n=>!expanded.has(n.id)).map(n=>{
    const row=graph.matrix[n.id];
    const open=nodes.reduce((k,m)=>k+Number(row[m.id].status==='open')+
      Number(graph.matrix[m.id][n.id].status==='open'),0);
    const rank=[Number(variable(n.bits)),Number(!seen.has(n.bits)),open,-n.depth];
    return {id:n.id,rank};
  }).sort(compare)[0];
}
function nextQuestion(graph,nodes,focus){
  return graph.agenda.map(({a,b,gain,reverseKnown},id)=>{
    const x=nodes[a],y=nodes[b];
    const link=x.parent===b||y.parent===a;
    const rank=[Number(a===focus||b===focus),Number(link),Number(reverseKnown),
      Number(variable(x.bits))+Number(variable(y.bits)),gain];
    return {a,b,id,rank};
  }).sort(compare)[0];
}
function expand(node,nodes,index,width,size){
  const events=[...engine.run({source:node.formula,size,depth:1,max:width,
    structural:true,domains:true,flip:true,swap:true,reduction:'canonical-v1'})];
  const end=events.pop();
  if(!end?.done||events[0].row.bits!==node.bits)throw Error('Radice incoerente');
  const moves=[];
  for(const {row} of events.slice(1)){
    const key=engine.key(engine.validate(engine.parse(row.formula)));
    let id=index.get(key);
    const fresh=id===undefined;
    if(fresh){
      id=nodes.length;
      nodes.push({id,parent:node.id,depth:node.depth+1,formula:row.formula,bits:row.bits});
      index.set(key,id);
    }
    moves.push({to:id,fresh,formula:row.formula,change:row.transformation});
  }
  return {moves,cut:end.cut,skipped:end.skipped,visits:end.used};
}
function rootNode(source,size){
  const {row}=engine.run({source,size,depth:0,max:1}).next().value;
  return {id:0,parent:null,depth:0,formula:row.formula,bits:row.bits};
}
function campaign(input,options){return execute(input,options)}
function execute(input,{until,checkpoint}={},feedback){
  const {c,source}=config(input);
  const stop=until??c.cycles;
  if(!Number.isInteger(stop)||stop<0||stop>c.cycles)throw Error('Pausa non valida');
  const nodes=[rootNode(source,c.size)],index=new Map([[engine.key(engine.parse(source)),0]]);
  const expanded=new Set(),queries=[],history=[],session=feedback??network.session(c.reuse);
  function rebuild(flush=false){
    return session.build({formulas:nodes.map(n=>n.formula),queries:queries.slice(),
      budget:c.budget,exact:false,size:c.size},flush);
  }
  let graph=rebuild();
  function ticket(){
    return {version,revision,cycles:history.length,
      digest:digest([c,nodes,history,queries,graph.matrix,graph.models])};
  }
  if(checkpoint && (!Number.isInteger(checkpoint.cycles)||checkpoint.cycles<0||
     checkpoint.cycles>stop))throw Error('Posizione non valida');
  function replay(){
    if(checkpoint && checkpoint.cycles===history.length){
      const t=ticket();
      if(checkpoint.version!==version||checkpoint.revision!==revision||checkpoint.digest!==t.digest)
        throw Error('Prefisso non riproducibile');
    }
  }
  replay();
  let reason='complete';
  while(history.length<stop){
    if(graph.campaign.trace.length>=c.budget){reason='budget';break}
    const selected=choose(nodes,graph,expanded);
    if(!selected){reason='exhausted';break}
    const focus=selected.id;
    expanded.add(focus);
    const generation=expand(nodes[focus],nodes,index,c.width,c.size);
    graph=rebuild();
    const steps=[];
    while(steps.length<c.questions&&graph.campaign.trace.length<c.budget){
      const q=nextQuestion(graph,nodes,focus);
      if(!q)break;
      const {a,b,rank}=q;
      queries.push([a,b]);
      graph=rebuild();
      steps.push({a,b,rank,status:graph.matrix[a][b].status});
    }
    const entry={selected,...generation,steps};
    if(feedback){
      const start=graph.formal.results.length;
      const before=graph;
      graph=rebuild(true);
      const end=graph.formal.results.length;
      const changed=[];
      graph.matrix.forEach((row,a)=>row.forEach(({status},b)=>{
        if(before.matrix[a][b].status!==status){
          if(before.matrix[a][b].status!=='open')throw Error('Conflitto fra JS e Lean');
          changed.push({a,b,status});
        }
      }));
      entry.feedback={start,end,changed};
    }
    history.push(entry);
    replay();
  }
  if(checkpoint&&history.length<checkpoint.cycles)throw Error('Prefisso non raggiungibile');
  if(history.length===stop&&stop<c.cycles)reason='paused';
  const stats=session.stats();
  const totals={proved:0,refuted:0,open:0};
  for(let i=0;i<nodes.length;i++)for(let j=0;j<nodes.length;j++)
    if(i!==j)totals[graph.matrix[i][j].status]++;
  return {version,revision,config:c,nodes,history,graph,reason,...(feedback?{mode:"feedback"}:{checkpoint:ticket()}),
    summary:{...totals,formulas:nodes.length,questions:queries.length,
      logicalNodes:graph.campaign.trace.length,work:stats,models:graph.models.length}};
}

// Replay from a definition, never trust an imported JS status. Budget formal
// requests separately. No derived edge is stamped as a direct Lean result.
function certify(input,limit){
  if(!Number.isInteger(limit)||limit<1||limit>80)throw Error('Limite Lean non valido');
  const report=campaign(input);
  const {formulas,queries,matrix}=report.graph;
  const pairs=queries.slice(0,limit);
  if(!pairs.length)return {...report,direct:[]};
  const [checked]=network.certify([{formulas,queries:pairs,leanBudget:limit,budget:0,exact:false}]);
  const direct=pairs.map(([a,b],k)=>{
    const r=checked.formal.results[k],js=matrix[a][b].status;
    if(r.left!==formulas[a]||r.right!==formulas[b])throw Error('Formula diversa dal controllo richiesto');
    if((js==='refuted'&&r.status==='lean-verified')||(js==='proved'&&r.status==='lean-refuted'))
      throw Error('Conflitto fra JS e Lean');
    return {a,b,js,status:r.status,index:k};
  });
  return {...report,direct,formal:checked.formal};
}
function adaptive(configs,limit,book){
  if(!Array.isArray(configs)||!configs.length||configs.length>49)throw Error('Lista di campagne non valida');
  if(!Number.isInteger(limit)||limit<1||limit>80)throw Error('Limite Lean non valido');
  if(book!==undefined)book=require("./memory").validate(book);
  const validated=configs.map(input=>config(input).c);
  return network.withFeedback(create=>validated.map(c=>({
    ...execute(c,{},create(limit,c.reuse,book)),leanBudget:limit
  })));
}
module.exports={campaign,certify,adaptive};
if(require.main===module){
  const request=JSON.parse(fs.readFileSync(0,'utf8').replace(/^\uFEFF/,''));
  if(!request||typeof request!=='object'||Object.keys(request).some(k=>
     !['config','until','checkpoint','leanBudget','feedback','book'].includes(k)))throw Error('Richiesta non valida');
  if(request.leanBudget!==undefined&&(request.until!==undefined||request.checkpoint!==undefined))
    throw Error('Per Lean eseguire una campagna intera');
  if(Object.hasOwn(request,'feedback')&&typeof request.feedback!=='boolean')throw Error('feedback non valido');
  if(request.book!==undefined&&!request.feedback)throw Error('La memoria richiede feedback');
  const report=request.feedback?adaptive([request.config],request.leanBudget,request.book)[0]:
    request.leanBudget===undefined?campaign(request.config,request):
    certify(request.config,request.leanBudget);
  console.log(JSON.stringify(report,null,2));
}
