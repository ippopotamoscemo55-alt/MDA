'use strict';
// Mine counterexamples, then use substitutions to search for valid special cases.
// Nothing from a later evaluation set is used to select the hypotheses.
const engine=require('../studio/engine')(require('../studio/spaces.json'));
const corpus=require('../studio/corpus.json');
const {campaign}=require('./autopilot');
const {abstract,refine}=require('./abstract');
const {pack}=require('./memory');
const {withVerifier}=require('./verify_discovery');
const truth='(all x X (eq x x))';
const models=engine.models.filter(m=>m.X.length<=3);
function passes(f){
  const tree=engine.validate(engine.parse(f));
  return models.every(m=>engine.decide(tree,m,{left:3000000}));
}
function eligible(tree){
  if(tree[0]!=='all'||tree[2]!=='S'||!['same','sub','open','closed'].includes(tree[3][0]))return false;
  const term=x=>typeof x==='string'?x===tree[1]:
    ['cl','int','neg','meet','join'].includes(x[0])&&x.slice(1).every(term);
  return tree[3].slice(1).every(term);
}
function instance(source,term){
  const tree=engine.validate(engine.parse(source));
  if(!eligible(tree))throw Error('Serve una legge in una variabile insiemistica');
  const replace=x=>typeof x==='string'?term:[x[0],...x.slice(1).map(replace)];
  let body=replace(tree[3]);
  if(JSON.stringify(term).includes('"B"'))body=['all','B','S',body];
  return engine.print(engine.validate(['all','A','S',body]));
}
function trainingTerms(){
  const out=[];
  for(const op of ['int','cl','neg']){
    out.push([op,'A']);
    for(const bin of ['meet','join'])out.push([bin,[op,'A'],[op,'B']]);
  }
  return out;
}
function collect(roots=corpus.map(x=>x.id)){
  if(!Array.isArray(roots)||!roots.length||roots.length>corpus.length||
     new Set(roots).size!==roots.length||roots.some(x=>!corpus.some(c=>c.id===x)))
    throw Error('Radici non valide');
  const families=new Map();
  for(const root of roots){
    const r=campaign({root});
    for(const n of r.nodes){
      const tree=engine.parse(n.formula);
      if(!eligible(tree))continue;
      if(tree[3][0]==='same'&&engine.print(tree[3][1])>engine.print(tree[3][2]))
        [tree[3][1],tree[3][2]]=[tree[3][2],tree[3][1]];
      const source=instance(engine.print(tree),'A');
      if(!families.has(source)){
        let family=null;
        if(!passes(source)){
          const variants=trainingTerms().map(t=>instance(source,t));
          family={source,variants,passing:variants.filter(passes),origins:[]};
        }
        families.set(source,family);
      }
      const family=families.get(source);
      if(!family)continue;
      const path=[];
      for(let v=n;v.parent!==null;v=r.nodes[v.parent]){
        const step=r.history.find(h=>h.selected.id===v.parent);
        path.unshift(step.moves.find(m=>m.fresh&&m.to===v.id).change);
      }
      family.origins.push({root,formula:n.formula,path});
    }
  }
  return {roots,eligible:families.size,families:[...families.values()].filter(Boolean)};
}
const questions=xs=>xs.map(right=>({left:truth,right}));
function mine(roots){
  const survey=collect(roots);
  const candidates=survey.families.filter(f=>f.passing.length>=2);
  const inputs=[...new Set(candidates.flatMap(f=>[f.source,...f.passing]))];
  if(!inputs.length)return {survey,rules:[],book:pack([])};
  return withVerifier((run,learn)=>{
    const evidence=run(questions(inputs));
    const byFormula=new Map(evidence.results.map(r=>[r.right,r]));
    const trials=[],rules=[];
    for(const f of candidates){
      const training=f.passing.filter(x=>{
        const r=byFormula.get(x);
        return r.status==='lean-verified'&&r.universal;
      });
      if(byFormula.get(f.source).status!=='lean-refuted'||training.length<2)continue;
      const template=abstract(training);
      const result=refine({training},run,learn);
      const trial=trials.length;
      trials.push({source:f.source,training,template,result});
      const reports=result.generalization?[result.generalization]:
        (result.alternatives??[]).filter(x=>x.accepted).map(x=>x.generalization);
      for(const report of reports){
        if(report.status!=='lean-verified'||report.verifiedInstances.length!==training.length)continue;
        rules.push({trial,template:report.template,batch:report.batch});
      }
    }
    const book=pack(rules.map(r=>trials[r.trial].training));
    return {survey,evidence,trials,rules,book};
  },{countermodels:true});
}
module.exports={mine,collect,instance,trainingTerms};
if(require.main===module){
  const roots=process.argv.slice(2);
  console.log(JSON.stringify(mine(roots.length?roots:undefined),null,2));
}
