'use strict';
// No catalogue of laws. Enumerate typed expressions from a small alphabet,
// generate both orientations, and rank only by syntax and finite behaviour.
const e=require('../studio/engine')(require('../studio/spaces.json'));
const {solve}=require('./modal');
const unary=['neg','int','cl'],binary=['meet','join'];
const names=['A','B','C'];
const print=e.print;
const wrap=(domains,body)=>[...domains].reduceRight((t,d,i)=>['all',names[i],d,t],body);
const formula=(d,l,r)=>print(wrap(d,['sub',l,r]));
function settings(x={}){
  const c={arity:2,depth:3,cycles:4,budget:48,operators:[...unary,...binary],...x};
  if(!x||typeof x!=='object'||Array.isArray(x)||Object.keys(x).some(k=>
    !['arity','depth','cycles','budget','operators'].includes(k)))throw Error('Configurazione non valida');
  for(const [k,min,max] of [['arity',2,3],['depth',2,4],['cycles',1,20],['budget',1,192]])
    if(!Number.isSafeInteger(c[k])||c[k]<min||c[k]>max)throw Error('Limite: '+k);
  if(!Array.isArray(c.operators)||new Set(c.operators).size!==c.operators.length||
     c.operators.some(op=>![...unary,...binary].includes(op))||
     !c.operators.some(op=>binary.includes(op)))throw Error('Alfabeto non valido');
  return c;
}
function grammar(c){
  // Each variable occurs exactly once per term. Identifying them later is
  // a separate step, used in the search for necessary conditions.
  const layer=[names.slice(0,c.arity).map((term,i)=>({term,mask:1<<i,ops:[]}))];
  for(let n=1;n<=c.depth;n++){
    const next=[];
    for(const op of c.operators){
      if(unary.includes(op)){
        for(const t of layer[n-1])if(t.term[0]!==op)
          next.push({term:[op,t.term],mask:t.mask,ops:[...t.ops,op].sort()});
      }else for(let i=0;i<n;i++)for(const a of layer[i])for(const b of layer[n-1-i]){
        if((a.mask&b.mask)||a.mask>b.mask)continue;
        next.push({term:[op,a.term,b.term],mask:a.mask|b.mask,ops:[...a.ops,...b.ops,op].sort()});
      }
    }
    layer.push(next);
  }
  return layer.flat().filter(t=>t.mask===(1<<c.arity)-1);
}
function profile(t,m,env){
  if(typeof t==='string')return env[names.indexOf(t)];
  const a=profile(t[1],m,env),all=(1<<m.X.length)-1;
  const interior=x=>m.O.reduce((u,o)=>((o&x)===o?u|o:u),0);
  switch(t[0]){
    case 'neg':return all^a;
    case 'int':return interior(a);
    case 'cl':return all^interior(all^a);
    case 'join':return a|profile(t[2],m,env);
    case 'meet':return a&profile(t[2],m,env);
    default:throw Error('Operatore fuori grammatica');
  }
}
function sample(arity){
  const rows=[];
  for(const m of e.models.filter(m=>m.X.length===2)){
    for(let k=0;k<4**arity;k++){
      const env=Array.from({length:arity},(_,i)=>(k>>(2*i))&3);
      let flags=0;
      env.forEach((v,i)=>{
        if(m.O.includes(v))flags|=1<<(2*i);
        if(m.C.includes(v))flags|=1<<(2*i+1);
      });
      rows.push({m,env,flags});
    }
  }
  return rows;
}
function exchange(t){
  if(typeof t==='string')return t==='A'?'B':t==='B'?'A':t;
  const args=t.slice(1).map(exchange);
  if(args.length===2&&print(args[0])>print(args[1]))args.reverse();
  return [t[0],...args];
}
function key(t){
  if(typeof t==='string')return t;
  const args=t.slice(1).map(key);
  return t[0]+'('+args.sort().join(',')+')';
}
function agenda(input){
  const c=settings(input),pool=grammar(c),rows=sample(c.arity),groups=new Map();
  for(const x of pool){
    const id=x.ops.join('.');
    if(!groups.has(id))groups.set(id,[]);
    const vals=rows.map(({m,env})=>profile(x.term,m,env));
    groups.get(id).push({...x,vals});
  }
  const pairs=[],seen=new Set(),all=(1<<(2*c.arity))-1;
  for(const [family,g] of groups)for(const [i,l] of g.entries())for(let j=i+1;j<g.length;j++){
    const r=g[j];
    const id=[l.term,r.term].map(key).sort().join(';');
    if(seen.has(id))continue;
    seen.add(id);seen.add([l.term,r.term].map(exchange).map(key).sort().join(';'));
    const sample=[{fail:0,survive:all},{fail:0,survive:all}];
    for(const [k,row] of rows.entries()){
      for(const d of [0,1])if(d?(r.vals[k]&~l.vals[k]):(l.vals[k]&~r.vals[k])){
        sample[d].fail++;sample[d].survive&=~row.flags;
      }
    }
    const repair=sample.some(t=>t.fail&&t.survive);
    const asymmetric=sample.filter(t=>!t.fail).length===1;
    const rank=[+repair,+asymmetric,+(l.term[0]!==r.term[0]),-l.ops.length];
    pairs.push({id,family,left:l.term,right:r.term,sample,rank});
  }
  return {terms:pool.length,pairs};
}
function select(pairs,history){
  // After a successful characterization, explore other operator families.
  const counts=new Map(),solved=new Set();
  for(const step of history){
    counts.set(step.pair.family,1+(counts.get(step.pair.family)??0));
    if(step.characterizations.length)solved.add(step.pair.family);
  }
  let best;
  for(const p of pairs){
    const rank=[p.rank[0],+!solved.has(p.family),-(counts.get(p.family)??0),...p.rank.slice(1)];
    const j=best?rank.findIndex((v,i)=>v!==best.rank[i]):-1;
    if(!best||(j>=0&&rank[j]>best.rank[j]))best={pair:p,rank};
  }
  return best;
}
function children(domains){
  const out=[];
  for(let i=0;i<domains.length;i++)if(domains[i]==='S')
    for(const d of ['O','C'])out.push(domains.slice(0,i)+d+domains.slice(i+1));
  return out;
}
function parents(domains){
  return [...domains].flatMap((d,i)=>d==='S'?[]:[domains.slice(0,i)+'S'+domains.slice(i+1)]);
}
function substitute(t,env){
  return typeof t==='string'?env[names.indexOf(t)]:[t[0],...t.slice(1).map(u=>substitute(u,env))];
}
function characterize(left,right,domains,operators){
  const fixed=[...domains].findIndex(x=>x!=='S');
  if(fixed<0||parents(domains).length!==1)return null;
  const inputNames=names.slice(0,domains.length);
  const rename=inputNames.map((x,i)=>i===fixed?'A':i===0?names[fixed]:x);
  const l=substitute(left,rename),r=substitute(right,rename);
  const pred=[domains[fixed]==='O'?'open':'closed','A'];
  let test=['sub',l,r];
  for(let i=domains.length-1;i>0;i--)test=['all',names[i],'S',test];
  const claim=print(['all','A','S',['iff',pred,test]]);
  const forward=formula(domains[fixed]+'S'.repeat(domains.length-1),l,r);
  const terms=['A'];
  for(const op of operators.filter(x=>unary.includes(x)))terms.push([op,'A']);
  for(const op of operators.filter(x=>unary.includes(x)))
    for(const t of terms.slice(1,4))if(t[0]!==op)terms.push([op,t]);
  for(const op of operators.filter(x=>binary.includes(x)))if(operators.includes('neg'))
    terms.push([op,'A',['neg','A']]);
  const attempts=[];
  for(const v of terms)for(const w of domains.length===3?terms:[null]){
    const args=domains.length===3?['A',v,w]:['A',v];
    const instance=['sub',substitute(l,args),substitute(r,args)];
    const converse=print(['all','A','S',['imp',instance,pred]]);
    const check=solve(converse);
    attempts.push({args:args.slice(1),status:check.status});
    if(check.status==='proof')return {claim,forward,converse,args:args.slice(1),attempts};
  }
  return {claim,forward,attempts};
}
module.exports={settings,agenda,select,formula,children,parents,characterize,grammar,profile,substitute};
