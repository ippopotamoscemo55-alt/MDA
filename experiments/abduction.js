'use strict';
// Synthesize a condition on A for a universally quantified inclusion T(A,B).
// Small models can reject necessity. They never confirm sufficiency.
const e=require('../studio/engine')(require('../studio/spaces.json'));
const {settings,grammar,profile,substitute}=require('./law_search');
const {solve}=require('./modal');
const {candidates}=require('./concepts');
const show=e.print, all=(v,t)=>['all',v,'S',t], both=t=>all('A',all('B',t));
const and=xs=>xs.reduceRight((x,y)=>['and',y,x]);
const guard=(t,ps)=>show(both(ps.length?['imp',and(ps),t]:t));
const options=settings({depth:3});
function samples(){
  const rows=[];
  for(const m of e.models.filter(m=>m.X.length<=3))
    for(let a=0;a<2**m.X.length;a++)rows.push({m,a});
  return rows;
}
function predicates(rows){
  const words=['A'];
  let layer=['A'];
  for(let i=0;i<3;i++){
    layer=layer.flatMap(t=>['int','cl','neg'].filter(op=>t[0]!==op).map(op=>[op,t]));
    words.push(...layer);
  }
  const bank=new Map();
  for(const x of words)for(const y of words){
    const p=['sub',x,y];
    const key=rows.map(({m,a})=>+(!!(profile(x,m,[a])&~profile(y,m,[a])))).join('');
    if(!key.includes('1')||!key.includes('0'))continue;
    if(!bank.has(key)||show(p).length<show(bank.get(key)).length)bank.set(key,p);
  }
  return [...bank].map(([key,p])=>({key,p}));
}
function tasks(){
  const rows=samples(),bank=predicates(rows),terms=new Map();
  const extra=grammar({...options,arity:3}).flatMap(({term})=>['A','B'].map(v=>({term:substitute(term,['A','B',v])})));
  for(const {term} of [...grammar(options),...extra]){
    const vals=rows.map(({m,a})=>Array.from({length:2**m.X.length},(_,b)=>profile(term,m,[a,b])));
    const key=vals.flat().join(',');
    if(!terms.has(key))terms.set(key,{term,vals});
  }
  const groups=new Map();
  for(const x of terms.values())for(const y of terms.values()){
    const sig=rows.map((_,i)=>+x.vals[i].some((v,j)=>v&~y.vals[i][j])).join('');
    if(!sig.includes('1')||!rows.some(({m,a},i)=>a>0&&a+1<2**m.X.length&&sig[i]==='0')||bank.some(q=>q.key===sig))continue;
    const pool=bank.filter(q=>rows.every((_,i)=>sig[i]==='1'||q.key[i]==='0'));
    if(!pool.length||!rows.every((_,i)=>sig[i]==='0'||pool.some(q=>q.key[i]==='1')))continue;
    if(!groups.has(sig))groups.set(sig,[]);
    const t=['sub',x.term,y.term];
    groups.get(sig).push({t,pool:pool.map(q=>q.p),group:[...groups.keys()].indexOf(sig)});
  }
  const out=[];
  for(const g of groups.values())g.sort((a,b)=>show(a.t).length-show(b.t).length);
  for(let i=0;i<Math.max(0,...[...groups.values()].map(g=>g.length));i++)
    for(const g of groups.values())if(g[i])out.push(g[i]);
  return out;
}
// Interpret each term on the concrete preorder returned by the solver.
function rejected(pool,w){
  const X=w.successors.map((_,i)=>i);
  if(X.length>8)return null;
  const O=[];
  for(let s=0;s<2**X.length;s++)
    if(X.every(i=>!(s&(1<<i))||w.successors[i].every(j=>s&(1<<j))))O.push(s);
  const a=w.valuations.reduce((v,x,i)=>v|((x&1)<<i),0);
  const val=t=>profile(t,{X,O},[a]);
  return pool.flatMap(([,l,r],i)=>val(l)&~val(r)?[i]:[]);
}
function* subsets(n,size,start=0){
  if(!size){yield [];return}
  for(let i=start;i<=n-size;i++)
    for(const tail of subsets(n,size-1,i+1))yield [i,...tail];
}
function necessary(t,p){
  const terms=candidates(options),instances=terms.map(x=>substitute(t,['A',x]));
  for(const size of [1,2])for(const ids of subsets(terms.length,size)){
    const formula=show(all('A',['imp',and(ids.map(i=>instances[i])),p]));
    if(solve(formula).status==='proof')return {formula,args:ids.map(i=>terms[i])};
  }
}
function learn({t,pool,group}){
  const trace=[],cuts=[],blocked=new Set(),cache=new Map();
  let skipped=0;
  const result={t,pool,group,trace};
  for(let size=0;size<=3;size++)for(const ids of subsets(pool.length,size)){
    if(ids.some(i=>blocked.has(i))||cuts.some(c=>!c.some(i=>ids.includes(i)))){skipped++;continue}
    const ps=ids.map(i=>pool[i]),forward=guard(t,ps),s=solve(forward);
    const step={ids,forward,status:s.status};
    trace.push(step);
    if(s.status==='model'){
      const cut=rejected(pool,s.witness);
      if(!cut)continue;
      if(cut.some(i=>ids.includes(i)))throw Error('Modello incoerente');
      step.cut=cut;cuts.push(cut);
      if(!cut.length)return {...result,skipped,stop:'pool'};
    }
    if(s.status!=='proof'||size<1)continue;
    for(const i of ids){
      if(!cache.has(i))cache.set(i,necessary(t,pool[i]));
      if(!cache.get(i))blocked.add(i);
    }
    if(ids.some(i=>blocked.has(i)))continue;
    const drops=ids.map(i=>guard(t,ids.filter(j=>i!==j).map(j=>pool[j])));
    if(!drops.every(f=>solve(f).status==='model'))continue;
    const claim=show(all('A',['iff',and(ps),all('B',t)]));
    return {...result,skipped,stop:'plan',plan:{ids,claim,forward,needs:ids.map(i=>cache.get(i)),drops}};
  }
  return {...result,skipped,stop:'budget'};
}
module.exports={tasks,learn,rejected,guard,subsets};

// Collapse points that agree on A and on the blocks reached in one step.
// The proposed quotient and the truth of the query are rechecked in Lean.
function quotient(t,w){
  const n=w.successors.length;
  if(n>8)return;
  let p=w.valuations.map(x=>x&1);
  for(let i=0;i<=n;i++){
    const keys=w.successors.map((s,k)=>p[k]+':'+[...new Set(s.map(j=>p[j]))].sort().join(','));
    const bank=[...new Set(keys)],q=keys.map(x=>bank.indexOf(x));
    if(p.every((v,k)=>q[k]===v))break;
    p=q;
  }
  const X=[...new Set(p)];
  if(X.length>=n||X.length>3)return;
  const successors=X.map(i=>[...new Set(w.successors[p.indexOf(i)].map(j=>p[j]))]);
  const valuations=X.map(i=>w.valuations[p.indexOf(i)]&1);
  const small={successors,valuations,masks:X};
  for(let b=0;b<2**X.length;b++){
    const instance=substitute(t,['A','B']);
    const O=[];
    for(let s=0;s<2**X.length;s++)if(X.every(i=>!(s&(1<<i))||successors[i].every(j=>s&(1<<j))))O.push(s);
    const val=x=>profile(x,{X,O},[valuations.reduce((v,k,j)=>v|(k<<j),0),b]);
    if(val(instance[1])&~val(instance[2]))return;
  }
  return {p,small,large:w,t};
}
module.exports.quotient=quotient;

function campaign({limit=7,notify=()=>{}}={}){
  if(!Number.isInteger(limit)||limit<1||limit>60)throw Error('Dimensione campagna');
  const agenda=tasks(),items=agenda.slice(0,limit).map(learn);
  const tests=new Set(),positive=[],negative=[];
  for(const item of items){
    for(const s of item.trace)if(s.status==='model')tests.add(s.forward);
    if(item.plan){
      item.plan.drops.forEach(f=>tests.add(f));
      item.positive=positive.push(item.plan)-1;
    }else if(item.stop==='pool'){
      const w=solve(item.trace.at(-1).forward).witness;
      const pair=quotient(item.t,w);
      if(pair)item.negative=negative.push(pair)-1;
    }
  }
  return require('./modal_verify').withModal(run=>{
    notify('Fase 2 · Verifico i controesempi e la rimozione delle ipotesi');
    const evidence=run([...tests]);
    notify('Fase 3 · Verifico le proiezioni fra spazi');
    const limits=run.obstructions(negative);
    notify('Fase 4 · Dimostro sufficienza e necessità');
    const laws=run.synthesis(positive);
    retry(run,laws,positive,notify);
    const data={format:'MDA-PROJECTION/1',available:agenda.length,items,evidence,limits,laws};
    for(const item of items)item.outcome=classify(data,item);
    return data;
  },{projection:true,exportSources:true});
}
function classify(data,item){
  const byText=new Map(data.evidence.results.map(r=>[r.right,r]));
  if(item.plan){
    const r=data.laws.results[item.positive];
    if(r?.right!==item.plan.claim||r.status!=='lean-verified')return 'open';
    if(item.plan.drops.some(t=>byText.get(t)?.status!=='lean-refuted'))return 'equivalence';
    return 'irredundant';
  }
  const obstruction=data.limits.results[item.negative];
  if(obstruction?.status==='lean-inexpressible'&&obstruction.right===guard(item.t,[]))return 'inexpressible';
  return 'open';
}
module.exports.campaign=campaign;
module.exports.classify=classify;

function retry(run,laws,plans,notify){
  const indices=laws.results.flatMap((r,i)=>r.status==='unverified'?[i]:[]);
  if(!indices.length)return;
  notify('Fase 5 · Riprovo '+indices.length+' dimostrazioni per casi');
  const next=run.retrySynthesis(indices.map(i=>plans[i]));
  if(next.version!==laws.version||JSON.stringify(laws.dependencies)!==JSON.stringify(next.dependencies))
    throw Error('Verificatore cambiato');
  laws.stats.retries=indices.length;
  laws.stats.batches+=next.stats.batches;
  Object.assign(laws.sources,next.sources);
  indices.forEach((i,j)=>{
    if(next.results[j].right!==laws.results[i].right)throw Error('Enunciato cambiato');
    laws.results[i]=next.results[j];
  });
}
module.exports.retry=retry;
