'use strict';
// Local search for topological laws. A type records truth at a point of
// each region variable and of each distinct interior. A missing interior
// needs a successor preserving all positive interiors and falsifying its body.
const engine=require('../studio/engine')([]);
const parse=s=>engine.validate(engine.parse(s));
const binary=(op,a,b)=>[op,a,b];
const neg=a=>['not',a];
const limit=13;
function compile(source){
  const tree=parse(source),vars=[],boxes=[],index=new Map(),conditions=[];
  let t=tree;
  const fail=()=>{throw Error('Fuori frammento modale')};
  while(t[0]==='all'){
    if(!['S','O','C'].includes(t[2])||vars.some(v=>v.name===t[1]))fail();
    vars.push({name:t[1],domain:t[2]});t=t[3];
  }
  if(!vars.length)fail();
  function box(body){
    const key=JSON.stringify(body);
    if(!index.has(key)){
      index.set(key,boxes.length);
      boxes.push(body);
    }
    return ['box',index.get(key)];
  }
  function term(a){
    if(typeof a==='string'){
      const id=vars.findIndex(v=>v.name===a);
      if(id<0)fail();
      return ['var',id];
    }
    switch(a[0]){
      case 'int':return box(term(a[1]));
      case 'cl':return neg(box(neg(term(a[1]))));
      case 'neg':return neg(term(a[1]));
      case 'meet':return binary('and',term(a[1]),term(a[2]));
      case 'join':return binary('or',term(a[1]),term(a[2]));
      default:fail();
    }
  }
  function atom(a){
    const x=term(a[1]);
    switch(a[0]){
      case 'same':return binary('iff',x,term(a[2]));
      case 'sub':return binary('imp',x,term(a[2]));
      case 'disj':return neg(binary('and',x,term(a[2])));
      case 'open':return binary('imp',x,box(x));
      case 'closed':return binary('imp',neg(x),box(neg(x)));
      default:fail();
    }
  }
  for(const [i,v] of vars.entries())if(v.domain!=='S'){
    const x=v.domain==='O'?['var',i]:neg(['var',i]);
    conditions.push({expr:binary('imp',x,box(x)),binder:i});
  }
  const premises=[];
  function premise(a,path){
    if(a[0]==='and'){
      premise(a[1],path+'.1');premise(a[2],path+'.2');
    }else conditions.push({expr:atom(a),path});
  }
  while(t[0]==='imp'){
    premise(t[1],'h'+premises.length);
    premises.push(t[1]);t=t[2];
  }
  const goal=atom(t);
  return {source:engine.print(tree),tree,vars,boxes,conditions,premises,goal};
}
function at([op,x,y],v,b){
  switch(op){
    case 'var':return !!(v&(1<<x));
    case 'box':return !!(b&(1<<x));
    case 'not':return !at(x,v,b);
    case 'and':return at(x,v,b)&&at(y,v,b);
    case 'or':return at(x,v,b)||at(y,v,b);
    case 'iff':return at(x,v,b)===at(y,v,b);
    case 'imp':return !at(x,v,b)||at(y,v,b);
    default:throw Error('Espressione sconosciuta');
  }
}
const subset=(a,b)=>(a&b)===a;
const bits=n=>{const out=[];for(let i=0;n;n>>>=1,i++)if(n&1)out.push(i);return out};
const violates=(rule,p)=>subset(rule.guard,p.mask)&&!(p.mask&(1<<rule.target));
// Retain only the implications actually needed for each local proposition.
// The check is over all initial valuations, before any elimination.
function dependencies(points,rules,bad){
  const covered=new Uint16Array(points.length);
  for(const r of rules)for(const p of points)if(violates(r,p))covered[p.id]++;
  const ids=[];
  for(const r of rules){
    if(points.some(p=>bad(p)&&covered[p.id]===1&&violates(r,p)))ids.push(r.id);
    else for(const p of points)if(violates(r,p))covered[p.id]--;
  }
  if(points.some(p=>bad(p)&&!covered[p.id]))throw Error('Dipendenza non giustificata');
  return ids;
}
function proof(points,rules){
  const final=dependencies(points,rules,p=>p.bad);
  const needed=new Set(final);
  for(let i=rules.length-1;i>=0;i--){
    if(!needed.has(i))continue;
    const r=rules[i];
    r.deps=dependencies(points,rules.slice(0,i),p=>
      subset(r.guard,p.mask)&&!!(p.missing&(1<<r.target)));
    for(const j of r.deps)needed.add(j);
  }
  return {rules:rules.filter(r=>needed.has(r.id)),final};
}
function model(points,boxes){
  const root=points.find(p=>p.bad),worlds=[root],seen=new Set([root.id]);
  for(const p of worlds){
    let need=((1<<boxes)-1)^p.mask;
    for(const w of worlds)if(subset(p.mask,w.mask))need&=~w.missing;
    while(need){
      let pick=null,best=0;
      for(const q of points)if(!seen.has(q.id)&&subset(p.mask,q.mask)){
        const gain=bits(q.missing&need).length;
        if(gain>best){pick=q;best=gain}
      }
      if(!pick)throw Error('Testimone mancante');
      seen.add(pick.id);worlds.push(pick);need&=~pick.missing;
    }
  }
  function supports(ws){
    return ws.every(p=>{
      let missing=0;
      for(const q of ws)if(subset(p.mask,q.mask))missing|=q.missing;
      return (missing|p.mask)===(1<<boxes)-1;
    });
  }
  for(let i=worlds.length-1;i>=1;i--)
    if(supports(worlds.filter((_,k)=>k!==i)))worlds.splice(i,1);
  return {kind:'modal-frame',valuations:worlds.map(p=>p.value),
    masks:worlds.map(p=>p.mask),successors:worlds.map(p=>
      worlds.flatMap((q,i)=>subset(p.mask,q.mask)?[i]:[]))};
}
function solve(source,{maxAtoms=limit,maxRules=96}={}){
  if(!Number.isInteger(maxAtoms)||maxAtoms<0||maxAtoms>limit||
    !Number.isInteger(maxRules)||maxRules<0||maxRules>256)throw Error('Limiti modali non validi');
  let c;
  try{c=compile(source)}
  catch(e){if(e.message==='Fuori frammento modale')return {status:'unsupported'};throw e}
  const n=c.vars.length,m=c.boxes.length,stats={variables:n,boxes:m,rounds:[]};
  if(n+m>maxAtoms)return {status:'limit',stats};
  const width=1<<m,points=[];
  for(let mask=0;mask<width;mask++)for(let value=0;value<(1<<n);value++){
    if(!c.conditions.every(h=>at(h.expr,value,mask)))continue;
    let missing=0;
    for(let i=0;i<m;i++)if(!at(c.boxes[i],value,mask))missing|=1<<i;
    if(missing&mask)continue; // interior is contained in its argument
    points.push({id:points.length,value,mask,missing,bad:!at(c.goal,value,mask)});
  }
  stats.initial=points.length;
  let live=points;
  const rules=[];
  while(live.some(p=>p.bad)){
    const missing=new Uint16Array(width),active=new Uint8Array(width);
    for(const p of live){missing[p.mask]|=p.missing;active[p.mask]=1}
    // Aggregate over all supersets of a positive interior mask.
    for(let bit=1;bit<width;bit<<=1)for(let k=0;k<width;k++)
      if(!(k&bit))missing[k]|=missing[k|bit];
    const start=rules.length;
    for(let mask=0;mask<width;mask++){
      if(!active[mask])continue;
      const lack=(width-1)&~(missing[mask]|mask);
      if(!lack)continue;
      let guard=mask;
      const target=bits(lack)[0];
      for(const b of bits(mask))if(!(missing[guard^(1<<b)]&(1<<target)))guard^=1<<b;
      if(rules.length===maxRules)return {status:'limit',stats};
      rules.push({id:rules.length,guard,target});
      for(let k=mask;k<width;k++)if(subset(guard,k)&&!(k&(1<<target)))active[k]=0;
    }
    if(start===rules.length){
      const witness=model(live,m);
      return {status:'model',stats,witness};
    }
    live=live.filter(p=>active[p.mask]);
    stats.rounds.push({remaining:live.length,generated:rules.length-start});
  }
  return {status:'proof',stats,...proof(points,rules)};
}
module.exports={compile,solve,bits};
