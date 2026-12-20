'use strict';
// First-order syntactic anti-unification over set terms. The same vector of
// disagreement terms must always give the same parameter, even across branches.
const engine=require('../studio/engine')([]);
const {syntax}=require('../studio/certificate')(engine);
const {generate}=require('./discover');
const truth='(all x X (eq x x))';
function unpack(source) {
  const tree=engine.validate(engine.parse(source)),vars=new Map();
  let body=tree;
  while(body[0]==='all'&&body[2]==='S'){
    vars.set(body[1],'v'+vars.size);
    body=body[3];
  }
  const term=t=>typeof t==='string'?vars.has(t):
    ['neg','meet','join','cl','int'].includes(t[0])&&t.slice(1).every(term);
  if(!['open','closed','same','sub','disj'].includes(body[0])||!body.slice(1).every(term))
    throw Error('Frammento richiesto: quantificatori universali su S e un predicato fra insiemi');
  return {tree,body,vars};
}
function abstract(examples) {
  if(!Array.isArray(examples)||examples.length<2)throw Error('Servono almeno due esempi');
  const bodies=examples.map(s=>unpack(s).body),op=bodies[0][0];
  if(!bodies.every(t=>t[0]===op))throw Error('Predicati incompatibili');
  const holes=new Map();
  function visit(ts) {
    const first=ts[0];
    if(Array.isArray(first)&&ts.every(t=>Array.isArray(t)&&t[0]===first[0]))
      return [first[0],...first.slice(1).map((_,j)=>visit(ts.map(t=>t[j+1])))];
    const key=JSON.stringify(ts);
    if(!holes.has(key))holes.set(key,'P'+holes.size);
    return holes.get(key);
  }
  let tree=[op,...bodies[0].slice(1).map((_,j)=>visit(bodies.map(t=>t[j+1])))];
  for(const name of [...holes.values()].reverse())tree=['all',name,'S',tree];
  const template=engine.print(engine.validate(tree));
  engine.parse(template);
  return template;
}
function match(template,source) {
  const general=unpack(template),specific=unpack(source),subst=new Map();
  function visit(t,u){
    if(typeof t==='string'){
      if(!subst.has(t))subst.set(t,u);
      return engine.print(subst.get(t))===engine.print(u);
    }
    return Array.isArray(u)&&t[0]===u[0]&&t.slice(1).every((a,i)=>visit(a,u[i+1]));
  }
  if(!visit(general.body,specific.body))return null;
  return [...general.vars.keys()].map(k=>subst.get(k));
}
function expression(t,env) {
  if(typeof t==='string')return env.get(t);
  const a=expression(t[1],env);
  if(t[0]==='int'||t[0]==='cl')return '('+(t[0]==='int'?'I':'K')+' s '+a+')';
  if(t[0]==='neg')return '(fun z => ¬ '+a+' z)';
  return '(fun z => '+a+' z '+(t[0]==='meet'?'∧':'∨')+' '+expression(t[2],env)+' z)';
}
// The instance proof uses just the synthesized general statement. It does
// not invoke the original tactics or consult outcomes of the held-out set.
function propose({training,heldOut=[]},restriction) {
  const pattern=abstract(training);
  const generic=engine.parse(pattern);
  const names=[...unpack(pattern).vars.keys()];
  const domains=restriction??'S'.repeat(names.length);
  if(domains.length!==names.length||!/^[SOC]+$/.test(domains))throw Error('Domini');
  let binder=generic;
  for(const d of domains){binder[2]=d;binder=binder[3]}
  const template=engine.print(generic);
  const candidate=generate(truth,template,0);
  const matches=[...training,...heldOut].map((s,i)=>{
    const {tree,vars}=unpack(s),args=match(pattern,s);
    const id=i+1,source=engine.print(tree);
    if(!args||!candidate?.universal)return {source,id,matched:!!args};
    const intros=[...vars.values()].map(v=>v+' _').join(' ');
    const checks=[],applied=[];
    for(const [j,t] of args.entries()){
      const term=expression(t,vars),dom=domains[j];
      if(dom==='S'){applied.push(term+' trivial');continue}
      const predicate=dom==='O'?'open':'closed';
      let goal=[predicate,t];
      for(const v of [...vars.keys()].reverse())goal=['all',v,'S',goal];
      const obligation=generate(truth,engine.print(goal));
      if(!obligation||obligation.proof.method!=='topology'||!obligation.universal)
        return {id,source,matched:true,missing:engine.print(goal)};
      const body=dom==='O'?term:'(fun w => ¬ '+term+' w)';
      checks.push('  have check'+j+' : s.opens '+body+' := by',
        ...obligation.proof.steps.slice(2).map(step=>'    '+step));
      applied.push(term+' check'+j);
    }
    const script=[
      'namespace Case'+id,
      'def target : Formula := '+syntax(tree),
      'theorem result'+id+' : target.text = '+JSON.stringify(source)+' ∧',
      '    ∀ {X : Type u} (s : MDA.Space X), satisfies s target := by',
      '  refine ⟨rfl, ?_⟩',
      '  intro X s',
      '  refine ⟨by decide, ?_⟩',
      '  unfold target',
      '  intro '+intros,
      '  have general := (Case0.result0.2.2.2 s).2',
      ...checks,
      '  exact general '+applied.join(' '),
      '#print axioms result'+id,
      'end Case'+id
    ].join('\n');
    return {id,source,matched:true,substitution:args.map(engine.print),script};
  });
  return {template,candidate,matches,trainingCount:training.length};
}
module.exports={abstract,match,propose};
if(require.main===module){
  const input=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
  const {withVerifier}=require('./verify_discovery');
  console.log(JSON.stringify(withVerifier((run,learn)=>refine(input,run,learn),{countermodels:true}),null,2));
}

// Selection uses only the training formulas. A restriction must also cover
// every training instance before being offered as an explanation.
function refine(input,run,learn){
  const pattern=abstract(input.training);
  const initial=run([{left:truth,right:pattern}]).results[0];
  if(initial.status==='lean-verified')return {initial,generalization:learn(input)};
  if(initial.status!=='lean-refuted'||unpack(pattern).vars.size>4)return {initial};
  const repairs=require('./repair').search([pattern],run);
  const alternatives=repairs.searches[0].minimal.map(key=>{
    const trial=learn({training:input.training},key);
    if(trial.status!=='lean-verified'||trial.verifiedInstances.length!==input.training.length)
      return {key,accepted:false,trial};
    return {key,accepted:true,generalization:learn(input,key)};
  });
  return {initial,repairs,alternatives};
}
module.exports.refine=refine;
