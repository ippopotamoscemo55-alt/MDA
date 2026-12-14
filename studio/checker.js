"use strict";
// Independent finite semantics: ordinary sets, open families, no bit masks.
function MDACheck(engine){
 function arena(w){
  if(!w||!Number.isInteger(w.n)||w.n<0||w.n>5||!Array.isArray(w.opens)||w.opens.length>32)
   throw Error('Spazio non ammesso');
  const X=Array.from({length:w.n},(_,i)=>i);
  const O=w.opens.map(a=>{
   if(!Array.isArray(a)||a.some(x=>!X.includes(x))||new Set(a).size!==a.length)throw Error('Punto non valido');
   return new Set(a);
  });
  const sub=(a,b)=>[...a].every(x=>b.has(x));
  const eq=(a,b)=>sub(a,b)&&sub(b,a);
  const belongs=(a,fam)=>fam.some(b=>eq(a,b));
  const meet=(a,b)=>new Set([...a].filter(x=>b.has(x)));
  const join=(a,b)=>new Set([...a,...b]);
  const neg=a=>new Set(X.filter(x=>!a.has(x)));
  const C=O.map(neg);
  const S=X.reduce((sets,x)=>sets.concat(sets.map(a=>new Set([...a,x]))),[new Set()]);
  if(!belongs(new Set(),O)||!belongs(new Set(X),O))throw Error('Assiomi di topologia violati');
  for(const u of O)for(const v of O)
   if(!belongs(meet(u,v),O)||!belongs(join(u,v),O))throw Error('Famiglia non chiusa');
  const domains={X,O,C,S};
  if(X.length<=3)domains.F=S.reduce((fs,a)=>fs.concat(fs.map(f=>[...f,a])),[[]]);
  const ops={'@member':belongs,'@union':f=>f.reduce(join,new Set()),not:a=>!a,eq:(x,y)=>x===y,iff:(x,y)=>x===y,same:eq,sub,meet,join,neg,
   sing:x=>new Set([x]),open:a=>belongs(a,O),closed:a=>belongs(a,C),
   in:(x,a)=>a.has(x),disj:(a,b)=>meet(a,b).size===0,
   cl:a=>C.filter(c=>sub(a,c)).reduce(meet,new Set(X)),
   int:a=>O.filter(o=>sub(o,a)).reduce(join,new Set())};
  function value(source,limit,trace=null){
   const expr=engine.validate(engine.parse(source));
   function go(t,env){
    if(--limit.left<0)throw Error('Budget di ricontrollo esaurito');
    if(typeof t==='string')return env.get(t);
    const [op,x,y,z]=t;
    if(op==='all'||op==='ex'){
     if(!domains[y])throw Error('Famiglie limitate a tre punti');
     const evalAt=v=>go(z,new Map(env).set(x,v));
     return op==='all'?domains[y].every(evalAt):domains[y].some(evalAt);
    }
    const a=go(x,env);
    if(op==='and')return a&&go(y,env);
    if(op==='or')return a||go(y,env);
    if(op==='imp')return !a||go(y,env);
    return ops[op](a,y===undefined?undefined:go(y,env));
   }
   const result=go(expr,new Map());
   if(trace&&result===false){
    // Explain the failing branch only. Do not select an arbitrary witness for ∃.
    let t=expr,env=new Map();
    const plain=v=>v instanceof Set?[...v]:Array.isArray(v)?v.map(plain):v;
    while(Array.isArray(t)){
     const [op,x,y,z]=t;
     if(op==='all'){
      const v=domains[y].find(a=>!go(z,new Map(env).set(x,a)));
      if(v===undefined)throw Error('Istanza non riproducibile');
      trace.push({variable:x,domain:y,value:plain(v)});
      env.set(x,v);t=z;
     }else if(op==='imp')t=y;
     else if(op==='and')t=go(x,env)?y:x;
     else{
      trace.push({failed:t,choices:op==='ex'?domains[y].length:null});
      break
     }
    }
   }
   return result;
  }
  return value;
 }
 function check(left,right,w,limit={left:500000}){
  try{
   const value=arena(w);
   const p=value(left,limit),q=value(right,limit);
   return {status:p===true&&q===false?'confirmed':'disagreement',premise:p,conclusion:q};
  }catch(e){return {status:'unchecked',reason:e.message}}
 }
 // Exact propositional tautologies over opaque, closed atoms.
 // No assertion that quantified atoms have a particular value.
 function propositional(left,right){
  const atoms=new Map(),ops=['and','or','not','iff','imp'];
  function lower(t){
   if(!ops.includes(t[0])){
    const key=engine.print(t);
    if(!atoms.has(key))atoms.set(key,atoms.size);
    return atoms.get(key);
   }
   return [t[0],...t.slice(1).map(lower)];
  }
  const a=lower(engine.validate(engine.parse(left))),b=lower(engine.validate(engine.parse(right)));
  if(atoms.size>9)return null;
  function val(t,mask){
   if(typeof t==='number')return Boolean(mask&(1<<t));
   const [op,l,r]=t,u=val(l,mask);
   switch(op){case 'not':return !u;case 'and':return u&&val(r,mask);case 'or':return u||val(r,mask);
    case 'imp':return !u||val(r,mask);case 'iff':return u===val(r,mask)}
  }
  const cases=1<<atoms.size;
  for(let m=0;m<cases;m++)if(val(a,m)&&!val(b,m))return null;
  return {atoms:[...atoms.keys()],cases};
 }
 return {arena,check,propositional};
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDACheck;
