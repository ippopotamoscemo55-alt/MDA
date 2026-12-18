'use strict';
// Abstract truth sets. Unknown atoms may vary independently at every occurrence.
// This enlarges the set of possible counterexamples, never shrinks it.
const F=1, T=2, BOTH=3;
const ops={and:(a,b)=>a&&b,or:(a,b)=>a||b,imp:(a,b)=>!a||b,iff:(a,b)=>a===b};
function combine(op,l,r) {
  let out=0;
  for(const a of [false,true]) for(const b of [false,true])
    if((l & (a?T:F)) && (r & (b?T:F))) out |= ops[op](a,b)?T:F;
  return out;
}
// With k distinct points named, a new variable either aliases one of them
// or names a fresh point. No other distinction survives the abstraction.
function abstract(tree,n) {
  let fuel=50000;
  const env=new Map();
  function visit([op,x,y,z],k) {
    if(--fuel<0) return BOTH;
    if(op==='eq') return env.get(x)===env.get(y)?T:F;
    if(op==='not') return combine('imp',visit(x,k),F);
    if(Object.hasOwn(ops,op)) return combine(op,visit(x,k),visit(y,k));
    if((op!=='all'&&op!=='ex')||y!=='X') return BOTH;
    const all=op==='all';
    let value=all?T:F;
    for(let i=0;i<Math.min(n,k+1);i++) {
      env.set(x,i);
      value=combine(all?'and':'or',value,visit(z,Math.max(k,i+1)));
      if(value===(all?F:T)) break;
    }
    env.delete(x);
    return value;
  }
  return visit(tree,0);
}
function depth([op,x,y,z]) {
  if(op==='all'||op==='ex') return y==='X'?1+depth(z):0;
  if(op==='not') return depth(x);
  return Object.hasOwn(ops,op)?Math.max(depth(x),depth(y)):0;
}
// Generate all labelled families containing empty and full. On a finite
// carrier binary closure suffices. No dependency on completeness of spaces.json.
function enumerate(n,checker) {
  const full=(1<<n)-1, out=[];
  const X=Array.from({length:n},(_,i)=>i);
  for(let bits=0;bits<2**Math.max(0,full-1);bits++) {
    const sets=Array.from({length:full+1},(_,i)=>i)
      .filter(i=>i===0||i===full||(bits & (1<<(i-1))));
    if(!sets.every(a=>sets.every(b=>sets.includes(a&b)&&sets.includes(a|b)))) continue;
    const witness={n,opens:sets.map(s=>X.filter(i=>s & (1<<i)))};
    out.push({witness,evaluate:checker.arena(witness)});
  }
  if(out.length!==[1,1,4,29][n]) throw Error('Enumerazione incompleta');
  return out;
}
module.exports=function create(engine,checker) {
  const tables=new Map(), worlds=new Map(), spectra=new Map();
  const lemmas=[], stats={evaluations:0,hits:0,abstractRuns:0};
  function spectrum(source) {
    if(!spectra.has(source)) {
      const t=engine.validate(engine.parse(source)), d=depth(t);
      const values=Array.from({length:d+1},(_,n)=>abstract(t,n));
      stats.abstractRuns+=values.length;
      spectra.set(source,values);
    }
    return spectra.get(source);
  }
  function table(source,n) {
    const key=JSON.stringify([source,n]);
    if(tables.has(key)) {stats.hits++;return tables.get(key)}
    if(!worlds.has(n)) worlds.set(n,enumerate(n,checker));
    const values=worlds.get(n).map(({evaluate})=>{
      stats.evaluations++;
      try {return evaluate(source,{left:500000})}
      catch(e) {if(e.message==='Budget di ricontrollo esaurito') return null;throw e}
    });
    const id=lemmas.length;
    const uniform=values.every(v=>v===true)?true:values.every(v=>v===false)?false:null;
    lemmas.push({source,n,uniform,values});
    tables.set(key,id);
    return id;
  }
  function decide(left,right,size) {
    const a=spectrum(left), b=spectrum(right);
    // Last cell represents every larger cardinal, including infinite ones.
    const cutoff=Math.max(a.length,b.length)-1, candidates=[];
    for(let n=0;n<=cutoff;n++)
      if((a[Math.min(n,a.length-1)]&T)&&(b[Math.min(n,b.length-1)]&F)) candidates.push(n);
    if(candidates.some(n=>n===cutoff||n>Math.min(size,3))) return null;
    const cases=[];
    for(const n of candidates) {
      const p=table(left,n), q=table(right,n);
      cases.push({n,p,q});
      const l=lemmas[p].values,r=lemmas[q].values;
      for(let i=0;i<l.length;i++) {
        if(l[i]===false||r[i]===true) continue;
        if(l[i]===null||r[i]===null) return null;
        const {witness}=worlds.get(n)[i];
        const evidence=checker.check(left,right,witness);
        if(evidence.status!=='confirmed') return null;
        return {status:'refuted',rule:'cardinality',witness,evidence,cutoff,cases};
      }
    }
    return {status:'proved',rule:'cardinality',cutoff,cases};
  }
  return {decide,lemmas,stats};
};
