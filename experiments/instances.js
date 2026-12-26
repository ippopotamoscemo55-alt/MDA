'use strict';
// Recover a simultaneous substitution by matching trees. A stored label
// only proposes a premise. The premise and the specialization are rechecked.
const e=require('../studio/engine')([]);
const {syntax}=require('../studio/certificate')(e);
const {emit}=require('./modal_lean');
const {solve}=require('./modal');
const {substitute}=require('./law_search');
const show=e.print;
function parse(text){
  const tree=e.validate(e.parse(text));
  if(show(tree)!==text)throw Error('Enunciato non canonico');
  let body=tree;
  const vars=[];
  while(body[0]==='all'&&body[2]==='S'){
    if(!/^[A-Za-z][A-Za-z0-9_]*$/.test(body[1]))return null;
    vars.push(body[1]);body=body[3];
  }
  if(!vars.length||body[0]!=='sub')return null;
  const term=t=>typeof t==='string'?vars.includes(t):
    ['int','cl','neg','meet','join'].includes(t[0])&&t.slice(1).every(term);
  return term(body[1])&&term(body[2])?{tree,vars,body}:null;
}
function match(source,target){
  const a=parse(source),b=parse(target);
  if(!a||!b)return null;
  const env=new Map();
  function visit(p,t){
    if(typeof p==='string'){
      if(!env.has(p))env.set(p,t);
      return show(env.get(p))===show(t);
    }
    return Array.isArray(t)&&p.length===t.length&&p[0]===t[0]&&p.slice(1).every((q,i)=>visit(q,t[i+1]));
  }
  if(!visit(a.body,b.body)||!a.vars.every(x=>env.has(x)))return null;
  return {source,target,bindings:a.vars.map(x=>[x,env.get(x)])};
}
function catalogue(){
  return require('./results/laboratorio/leggi.json').evidence
    .filter(x=>x.status==='lean-verified'&&parse(x.right))
    .map(x=>x.right).sort((a,b)=>a.length-b.length);
}
function find(target,bank){
  for(const src of bank){
    if(src===target)continue;
    const plan=match(src,target);
    if(plan&&solve(src).status==='proof')return plan;
  }
}
function leanTerm(t){
  if(typeof t==='string'){
    if(!/^[A-Za-z][A-Za-z0-9_]*$/.test(t))throw Error('Nome');
    return '(.var '+JSON.stringify(t)+')';
  }
  if(Array.isArray(t)&&t.length===2&&['sing','@union'].includes(t[0])&&typeof t[1]==='string'&&/^[A-Za-z][A-Za-z0-9_]*$/.test(t[1]))
    return '(.'+(t[0]==='sing'?'sing':'unionF')+' '+JSON.stringify(t[1])+')';
  if(!Array.isArray(t)||!['neg','int','cl','meet','join'].includes(t[0]))throw Error('Termine');
  return '(.'+(t[0]==='int'?'interior':t[0])+' '+t.slice(1).map(leanTerm).join(' ')+')';
}
function instance(plan,index=0){
  if(!Number.isSafeInteger(index)||index<0)throw Error('Indice');
  const a=parse(plan.source),b=parse(plan.target),premise=emit(plan.source,0);
  if(!a||!b||!premise?.universal)return null;
  const ns='Seed'+index;
  const sigma=plan.bindings.slice().reverse().map(([x,t])=>{
    if(!a.vars.includes(x))throw Error('Variabile');
    return '('+JSON.stringify(x)+', '+leanTerm(t)+')';
  });
  const ctx=b.vars.reduce((v,x)=>'(MDA.Core.bind '+v+' '+JSON.stringify(x)+' (some .S))','(fun _ => none)');
  const env=b.vars.reduce((v,x,i)=>'(extend '+v+' '+JSON.stringify(x)+' .S v'+i+')','(initial X)');
  const source=['namespace '+ns,premise.source,'end '+ns,'namespace Case'+index,
    'open MDA.ParallelSubst','def conclusion : Formula := '+syntax(b.tree),
    'def mapping : MDA.ParallelSubst.Map := ['+sigma.join(', ')+']',
    'set_option maxHeartbeats 4200000 in',
    'theorem result'+index+' : conclusion.text = '+JSON.stringify(plan.target)+' ∧',
    '    conclusion.ok (fun _ => none) = true ∧',
    '    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by',
    '  refine ⟨rfl, by decide, ?_⟩','  intro X s','  refine ⟨by decide, ?_⟩',
    '  intro '+b.vars.map((_,i)=>'v'+i+' _').join(' '),
    '  exact MDA.ParallelSubst.reuse s mapping '+syntax(a.body)+' '+syntax(b.body)+' '+env+
      ' (Γ := '+ctx+') rfl ('+ns+'.Case0.result0.2.2 s)',
    '#print axioms result'+index,'end Case'+index].join('\n');
  return {right:plan.target,source,universal:true,proof:{method:'parallel',premise:plan.source,bindings:plan.bindings}};
}
function benchmark(){
  const bank=catalogue(),goals=new Set();
  for(const src of bank){
    const a=parse(src);
    if(a.vars.join(',')!=='A,B')continue;
    for(const depth of [0,2,7]){
      let left='B',right='A';
      for(let i=0;i<depth;i++){
        left=[i%2?'cl':'int',left];right=[i%2?'int':'cl',right];
      }
      const t=substitute(a.body,[left,right]);
      goals.add(show(['all','A','S',['all','B','S',t]]));
    }
  }
  return [...goals].filter(g=>!bank.includes(g)).map(target=>{
    const plan=find(target,bank);
    if(!plan)throw Error('Schema mancante');
    return {...plan,direct:solve(target).status};
  });
}
module.exports={leanTerm,parse,match,catalogue,find,instance,benchmark};

// An archived theorem is a hint. If its fresh compilation fails, try direct search.
function route(targets,verify,bank){
  const plans=[],indices=[],results=Array(targets.length).fill(null);
  targets.forEach((text,i)=>{
    const p=find(text,bank);
    if(p){plans.push(p);indices.push(i)}
  });
  if(!plans.length)return verify(targets);
  const a=verify.instances(plans);
  a.results.forEach((r,j)=>{
    if(r.status==='lean-verified'&&r.right===targets[indices[j]])results[indices[j]]=r;
  });
  const missing=results.flatMap((r,i)=>r?[]:[i]);
  if(!missing.length)return {...a,results};
  const b=verify(missing.map(i=>targets[i]));
  missing.forEach((i,j)=>{results[i]=b.results[j]});
  return {...b,results,...(a.sources?{sources:{...a.sources,...b.sources}}:{}),
    stats:{batches:a.stats.batches+b.stats.batches,reused:a.stats.reused+b.stats.reused}};
}
module.exports.route=route;
