'use strict';
// Bits of a point type: 1 = singleton open, 2 = singleton closed.
// Bit i of a support means some point has type i. See §54 for completeness.
const engine = require('../studio/engine')(require('../studio/spaces.json'));
const checker = require('../studio/checker')(engine);
const parse = s => engine.validate(engine.parse(s));
const types = [0,1,2,3];
const has = (mask,i)=>Boolean(mask & (1<<i));
const support = m => m.X.reduce((mask,x)=>{
  const t = Number(m.O.includes(1<<x)) + 2*Number(m.C.includes(1<<x));
  return mask | (1<<t);
},0);
const worlds = new Map();
for (const m of [...engine.models].sort((a,b)=>a.X.length-b.X.length)) {
  const mask = support(m);
  if (worlds.has(mask)) continue;
  const w = {n:m.X.length,opens:m.O.map(o=>m.X.filter(x=>has(o,x)))};
  checker.arena(w);
  worlds.set(mask,{kind:'finite',mask,witness:w});
}
for (const mask of [4,12])
  worlds.set(mask,{kind:'cofinite-N',mask,isolatedSummand:mask===12});
const masks = [...worlds.keys()];
if (masks.length!==14 || worlds.has(2) || worlds.has(10))
  throw Error('Catalogo dei supporti incompleto');

function supported([op,a,b,c]) {
  switch(op) {
    case 'open': case 'closed': return a[0]==='sing';
    case 'eq': return a===b;
    case 'all': case 'ex': return b==='X' && supported(c);
    case 'not': return supported(a);
    case 'and': case 'or': case 'imp': case 'iff': return supported(a)&&supported(b);
    default: return false;
  }
}
function evaluate(tree,mask) {
  const domain = types.filter(i=>has(mask,i)), env = new Map();
  function ev([op,a,b,c]) {
    switch(op) {
      case 'all': case 'ex': {
        const test = t=>{env.set(a,t);return ev(c)};
        return op==='all'?domain.every(test):domain.some(test);
      }
      case 'eq': return true; // only x=x passes supported()
      case 'open': return Boolean(env.get(a[1])&1);
      case 'closed': return Boolean(env.get(a[1])&2);
      case 'not': return !ev(a);
      case 'and': return ev(a)&&ev(b);
      case 'or': return ev(a)||ev(b);
      case 'imp': return !ev(a)||ev(b);
      case 'iff': return ev(a)===ev(b);
      default: throw Error('Fuori frammento');
    }
  }
  return ev(tree);
}
function profile(source) {
  const t=parse(source);
  return supported(t)?masks.filter(m=>evaluate(t,m)):null;
}
function replay(left,right,world) {
  if (!world || JSON.stringify(worlds.get(world.mask))!==JSON.stringify(world)) return false;
  const a=profile(left), b=profile(right);
  if (!a || !b || !a.includes(world.mask) || b.includes(world.mask)) return false;
  return world.kind!=='finite'||checker.check(left,right,world.witness).status==='confirmed';
}
function decide(left,right) {
  const a=profile(left), b=profile(right);
  if (!a || !b) return null;
  const failures=a.filter(m=>!b.includes(m));
  const result={rule:'point-types',premise:a,conclusion:b,failures};
  if (!failures.length) return {...result,status:'proved'};
  const world=structuredClone(worlds.get(failures[0]));
  return {...result,status:replay(left,right,world)?'refuted':'review',world};
}

// Find a single local condition on every point. Reject vacuity and conditions
// that imply the target by themselves. Prefer preserving more premise models.
function repairs(left,right) {
  const r=decide(left,right);
  if (r?.status!=='refuted') return [];
  const out=[];
  const literal=(p,yes)=>yes?p:'(not '+p+')';
  for (let allowed=1;allowed<15;allowed++) {
    const keep=r.premise.filter(m=>(m&allowed)===m);
    if (!keep.some(Boolean) || r.failures.some(m=>keep.includes(m))) continue;
    if (!masks.some(m=>(m&allowed)===m && !r.conclusion.includes(m))) continue;
    const terms=types.filter(i=>has(allowed,i)).map(i=>
      '(and '+literal('(open (sing x))',i&1)+' '+literal('(closed (sing x))',i&2)+')');
    const O='(open (sing x))', C='(closed (sing x))';
    const short={3:literal(C,false),5:literal(O,false),10:O,12:C,
      9:'(iff '+O+' '+C+')',11:'(imp '+C+' '+O+')',13:'(imp '+O+' '+C+')',
      14:'(or '+O+' '+C+')'};
    const h='(all x X '+(short[allowed] || terms.reduce((a,b)=>'(or '+a+' '+b+')'))+')';
    if (JSON.stringify(profile(h))!==JSON.stringify(masks.filter(m=>(m&allowed)===m)))
      throw Error('Sintesi incoerente');
    const combined='(and '+left+' '+h+')';
    let check;
    try { check=decide(combined,right); } catch { continue; }
    if (check?.status==='proved') out.push({h,keep,allowed,check});
  }
  for (const candidate of out) {
    const a=profile(candidate.h);
    candidate.weakerAlternatives=out.filter(other=>{
      const b=profile(other.h);
      return a.length<b.length && a.every(m=>b.includes(m));
    }).map(other=>other.allowed);
  }
  return out.sort((a,b)=>b.keep.length-a.keep.length || a.weakerAlternatives.length-b.weakerAlternatives.length || a.h.length-b.h.length);
}
module.exports={profile,decide,replay,repairs,support};
if (require.main===module) {
  const {left,right}=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
  const inspect=(a,b)=>({result:decide(a,b),repairs:repairs(a,b)});
  console.log(JSON.stringify({forward:inspect(left,right),back:inspect(right,left)},null,2));
}
