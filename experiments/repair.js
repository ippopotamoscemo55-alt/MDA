'use strict';
// Explore the product order S < O, S < C on outer universal set binders.
// Necessity is certified by an explicit refutation for each immediate weakening.
const e=require('../studio/engine')([]);
const {withVerifier}=require('./verify_discovery');
const truth='(all x X (eq x x))';
function variants(source) {
  const tree=e.validate(e.parse(source)),binders=[];
  for(let t=tree;t[0]==='all';t=t[3])if(t[2]==='S')binders.push(t);
  if(!binders.length||binders.length>4)throw Error('Servono da 1 a 4 quantificatori universali su S nel prefisso');
  const out=[];
  function walk(i,key){
    if(i===binders.length){
      const parents=[];
      for(let j=0;j<key.length;j++)if(key[j]!=='S')parents.push(key.slice(0,j)+'S'+key.slice(j+1));
      out.push({key,parents,right:e.print(tree)});
      return;
    }
    for(const d of ['S','O','C']){
      binders[i][2]=d;
      walk(i+1,key+d);
    }
    binders[i][2]='S';
  }
  walk(0,'');
  return {variables:binders.map(t=>t[1]),out:out.sort((a,b)=>a.parents.length-b.parents.length)};
}
function search(inputs,run) {
  if(!Array.isArray(inputs))throw Error('Lista attesa');
  const jobs=inputs.map(variants);
  {
    const report=run(jobs.flatMap(job=>job.out.map(({right})=>({left:truth,right}))));
    let offset=0;
    const searches=jobs.map(({variables,out})=>{
      const nodes=out.map(x=>({...x,result:offset++}));
      const lookup=new Map(nodes.map(n=>[n.key,report.results[n.result]]));
      const minimal=[],unresolved=[];
      for(const {key,parents} of nodes){
        if(!parents.length)continue;
        const r=lookup.get(key);
        if(r.status!=='lean-verified'||!r.universal)continue;
        if(parents.every(p=>lookup.get(p).status==='lean-refuted'))minimal.push(key);
        else if(!parents.some(p=>lookup.get(p).status==='lean-verified'))unresolved.push(key);
      }
      return {variables,nodes,minimal,unresolved};
    });
    return {searches,report};
  }
}
function repair(inputs){
  return withVerifier(run=>search(inputs,run),{countermodels:true});
}
module.exports={variants,repair,search};
if(require.main===module)console.log(JSON.stringify(repair(JSON.parse(require('node:fs').readFileSync(0,'utf8'))),null,2));
