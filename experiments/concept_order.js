'use strict';
// The vertices are produced by the previous stage. Grouping by predictions
// here is only for scheduling. Each reported edge has its own Lean theorem.
const engine=require('../studio/engine')([]);
const {solve}=require('./modal');
function graph(study,run,limit=48){
  if(!Number.isSafeInteger(limit)||limit<0||limit>192)throw Error('Budget non valido');
  const vertices=[];
  study.plans.forEach((p,i)=>{
    if(run&&study.formal.results[i].status!=='lean-verified')return;
    if(!vertices.some(v=>v.predicate===p.predicate))
      vertices.push({predicate:p.predicate,from:i});
  });
  const matrix=vertices.map((v,i)=>vertices.map((w,j)=>{
    if(i===j)return null;
    const source=engine.print(['all','A','S',['imp',engine.parse(v.predicate),engine.parse(w.predicate)]]);
    return {i,j,source,proposal:solve(source).status};
  }));
  const edges=matrix.flat().filter(x=>x?.proposal==='proof');
  for(const a of edges){
    const middles=vertices.flatMap((_,k)=>matrix[a.i][k]?.proposal==='proof'&&
      matrix[k][a.j]?.proposal==='proof'?[k]:[]);
    a.via=middles;
  }
  edges.sort((a,b)=>a.via.length-b.via.length);
  const selected=new Set();
  for(const x of edges){
    if(selected.size+2>limit)break;
    selected.add(x);selected.add(matrix[x.j][x.i]);
  }
  const questions=[...selected],report={vertices,questions,considered:matrix.length*(matrix.length-1),
    predictions:edges.length};
  if(!run)return report;
  const formal=run(questions.map(x=>x.source));
  const links=[];
  for(const [k,q] of questions.entries()){
    const r=formal.results[k];
    if(r.right!==q.source)throw Error('Arco non corrispondente');
    if(r.status!=='lean-verified')continue;
    const back=questions.indexOf(matrix[q.j][q.i]);
    const reverse=formal.results[back]?.status;
    links.push({i:q.i,j:q.j,proof:k,back,relation:reverse==='lean-refuted'?'strict':
      reverse==='lean-verified'?'equivalent':'implication'});
  }
  return {...report,formal,links};
}
module.exports={explore:(s,n)=>graph(s,null,n),certify:(s,n,opts)=>
  require('./modal_verify').withModal(run=>graph(s,run,n),opts)};

function paths(g){
  const paths=[];
  for(const [i] of g.vertices.entries()){
    const seen=new Set([i]),todo=[{j:i,path:[]}];
    for(const node of todo)for(const edge of g.links){
      if(edge.i!==node.j||seen.has(edge.j))continue;
      if(g.formal.results[edge.proof]?.status!=='lean-verified')throw Error('Arco non verificato');
      const path=node.path.concat(edge.proof),j=edge.j;
      seen.add(j);todo.push({j,path});
      if(path.length>1&&path.length<=12)paths.push({i,j,path});
    }
  }
  return paths;
}
function close(g,limit=96,opts){
  if(!Number.isSafeInteger(limit)||limit<0||limit>192)throw Error('Limite dei cammini non valido');
  const proposed=paths(g),pending=proposed.slice(0,limit);
  if(!pending.length)return {...g,paths:[],reachable:proposed.length};
  return require('./modal_verify').withModal(run=>{
    const derived=run.paths(pending.map(x=>x.path.map(k=>g.formal.results[k].right)));
    const verified=[];
    for(const [k,p] of pending.entries()){
      const r=derived.results[k];
      const expected=engine.print(['all','A','S',['imp',engine.parse(g.vertices[p.i].predicate),
        engine.parse(g.vertices[p.j].predicate)]]);
      if(r.right!==expected)throw Error('Cammino disallineato');
      if(r.status==='lean-verified')verified.push({...p,proof:k});
    }
    return {...g,paths:verified,derived,reachable:proposed.length};
  },opts);
}
module.exports.paths=paths;
module.exports.close=close;
