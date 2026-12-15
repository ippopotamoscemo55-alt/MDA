"use strict";
// Evidence is attached to a *direction*, independent of any editorial verdict.
function MDAResearch(engine,checker){
 // Input must already be a validated concrete formula. Keep the original
 // canonical serialization for saved research and corpus references.
 function alphaKey(tree){
  function visit(t,scope){
   if(typeof t==='string'){
    const index=scope.lastIndexOf(t);
    if(index<0)throw Error('Variabile libera nella chiave alfa');
    return 'v'+index
   }
   if(t[0]==='all'||t[0]==='ex')return [t[0],t[2],visit(t[3],scope.concat(t[1]))];
   return [t[0],...t.slice(1).map(x=>visit(x,scope))];
  }
  return JSON.stringify(visit(tree,[]));
 }
 function canonical(source){return alphaKey(engine.validate(engine.parse(source)))}
 // M9: search for a single additional hypothesis eliminating every
 // observed countermodel without making the premise vacuous.
 const pool=[
  ['T0','T₀','(all x X (all y X (ex U O (imp (not (eq x y)) (not (iff (in x U) (in y U)))))))'],
  ['T1','T₁','(all x X (closed (sing x)))'],
  ['T3','Regolarità senza T₁','(all x X (all F C (ex U O (ex V O (imp (not (in x F)) (and (in x U) (and (sub F V) (disj U V))))))))'],
  ['T4','Normalità senza T₁','(all A C (all B C (ex U O (ex V O (imp (disj A B) (and (sub A U) (and (sub B V) (disj U V))))))))'],
  ['CONN','Connessione','(all U O (imp (closed U) (or (all x X (in x U)) (all x X (not (in x U))))))'],
  ['T2-M3','Iperconnessione','(all U O (all V O (imp (and (ex x X (in x U)) (ex y X (in y V))) (not (disj U V)))))']
 ];
 function profiles(size){
  return pool.map(([anchor,title,h])=>{
   const term=engine.validate(engine.parse(h)),models=engine.models.filter(m=>m.X.length<=size);
   return {anchor,title,h,bits:models.map(m=>engine.decide(term,m,{left:3000000})?'1':'0').join('')};
  });
 }
 function repairs(row,target,features){
  const found=[];
  if(row.bits.includes('?')||target.includes('?')||row.evidence.forward?.status!=='confirmed')return found;
  for(const f of features){
   let keep=0,bad=0,alone=0;
   for(let i=0;i<target.length;i++){
    if(f.bits[i]!=='1')continue;
    if(target[i]==='0')alone++;
    if(row.bits[i]==='1'){
     keep++;
     if(target[i]==='0')bad++;
    }
   }
   if(!bad&&alone&&keep>1&&keep<row.count)
    found.push({anchor:f.anchor,title:f.title,h:f.h,keep,removed:row.count-keep});
  }
  return found.sort((a,b)=>b.keep-a.keep)
 }
 // Compute directional failures separately. A common profile is not a proof.
 function compare(formula,corpus,size=3){
  const models=engine.models.filter(m=>m.X.length<=size);
  function profile(source){
   const t=engine.validate(engine.parse(source));
   return models.map(m=>engine.decide(t,m,{left:3000000}));
  }
  const left=profile(formula);
  return corpus.map(([title,h])=>{
   const right=profile(h);
   const forward=left.findIndex((v,i)=>v&&!right[i]);
   const back=right.findIndex((v,i)=>v&&!left[i]);
   const status=forward<0&&back<0?'coincident':forward<0?'forward':back<0?'back':'distinct';
   return {title,h,status,forward,back,total:left.length,positive:right.filter(Boolean).length};
  });
 }
 function pairs(row,target,features){
  const found=[];
  for(const [i,a] of features.entries())for(const b of features.slice(i+1)){
   // Both premises must individually admit a countermodel.
   const fails=f=>[...row.bits].some((v,j)=>v==='1'&&target[j]==='0'&&f.bits[j]==='1');
   if(!fails(a)||!fails(b))continue;
   const h='(and '+a.h+' '+b.h+')';
   try{engine.validate(engine.parse('(and '+row.formula+' '+h+')'))}catch{continue}
   const bits=[...a.bits].map((v,j)=>v==='1'?b.bits[j]:'0').join('');
   for(const hit of repairs(row,target,[{h,bits,title:a.title+' + '+b.title}])){
    found.push({...hit,anchors:[a.anchor,b.anchor],minimalOnSample:true});
   }
  }
  return found
 }
 // Saved nodes bypass parse. Check their shape before print, key or decide.
 function checkQueue(config,c,state){
  const q=state.cursor.queue,fail=()=>{throw Error('Ripresa incompatibile: albero o provenienza non validi.')};
  if(!Array.isArray(q)||q.length>config.max||!Array.isArray(state.rows))fail();
  for(let i=0;i<q.length;i++){
   const item=q[i];
   if(!item||!Number.isInteger(item.depth)||item.depth>config.depth)fail();
   if(i===0){
    if(item.parent!==null||item.depth!==0||item.path!=='0')fail();
   }else if(!Number.isInteger(item.parent)||item.parent<0||item.parent>=state.cursor.next||
     item.parent>=i||item.depth!==q[item.parent].depth+1)fail();
   if(i>0){
    if(typeof item.path!=='string'||!/^0(?:\.[123]){0,32}$/.test(item.path))fail();
    let before=q[item.parent].tree,after=item.tree;
    for(const step of item.path.split('.').slice(1)){
     const j=Number(step);
     if(!Array.isArray(before)||!Array.isArray(after)||before.length!==after.length||
        before[0]!==after[0]||j>=before.length||(['all','ex'].includes(before[0])&&j!==3))fail();
     before=before[j];after=after[j];
    }
   }
   // validate visits at most 180 nodes, excluding two labels per quantifier (at most ten).
   const pending=[[item.tree,0]];let count=0;
   while(pending.length){
    const [t,d]=pending.pop();
    if(++count>200||d>32)fail();
    if(typeof t==='string'){if(t.length>2400)fail();continue}
    if(!Array.isArray(t)||typeof t[0]!=='string'||t[0].length>2400||t.length>4)fail();
    for(let j=1;j<t.length;j++)pending.push([t[j],d+1]);
   }
   const source=engine.print(item.tree);
   try{
    const parsed=engine.validate(engine.parse(source),c.gens);
    if(JSON.stringify(parsed)!==JSON.stringify(item.tree))fail();
   }catch{fail()}
   if(i===0&&source!==engine.print(c.root))fail();
   if(i<state.cursor.next&&(state.rows[i]?.pattern!==source||state.rows[i]?.id!==i))fail();
  }
 }
 // Signature positions have meaning only relative to the same ordered models.
 function checkSignatures(config,c,state,models){
  const cur=state.cursor,fail=()=>{throw Error('Ripresa incompatibile: firme o modelli non allineati.')};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const wellFormed=s=>typeof s==='string'&&s.length===models.length&&/^[01]*[?]*$/.test(s);
  if(!wellFormed(cur.target)||!Array.isArray(cur.signatures))fail();
  if(Object.hasOwn(state,'modelOrder')){
   if(!same(state.modelOrder,models.map(m=>m.m)))fail();
  }else{
   // Old checkpoints did not store model identity. Replay only the old prefix
   // before accepting its cached signatures under the current catalogue.
   const replay=engine.run(config);
   for(const stored of state.rows){
    const row=replay.next().value?.row;
    if(!row||row.pattern!==stored.pattern||row.bits!==stored.bits)fail()
   }
  }
  // Recompute the target once using the production evaluator and its own budget.
  const goal=engine.concrete(c.goal,c.gens),budget={left:3000000};
  let target='';
  for(const m of models){
   try{target+=engine.decide(goal,m,budget)?'1':'0'}
   catch(err){
    if(typeof err!=='symbol'||budget.left>=0)throw err;
    target=target.padEnd(models.length,'?');break
   }
  }
  if(target!==cur.target)fail();
  function checkResult(result,a,b){
   let unknown=false;
   for(let i=0;i<a.length;i++){
    if(a[i]==='1'&&b[i]==='0'){
     const m=models[i];
     if(result?.status!=='refuted'||result.witness?.n!==m.X.length||
       !same(result.witness.opens,m.O.map(mask=>m.X.filter(x=>mask&(1<<x)))))fail();
     return
    }
    if(a[i]!=='0'&&b[i]!=='1'&&(a[i]==='?'||b[i]==='?'))unknown=true
   }
   if(result?.status!==(unknown?'unknown':'bounded')||result.witness!==undefined)fail()
  }
  const groups=new Map();
  for(const row of state.rows){
   const bits=row.bits;
   if(!wellFormed(bits)||row.total!==models.length||row.count!==bits.split('1').length-1||
     row.formula!==engine.print(engine.concrete(cur.queue[row.id].tree,c.gens)))fail();
   if(!bits.includes('?')&&!groups.has(bits))groups.set(bits,groups.size+1);
   if(row.group!==(groups.get(bits)??null))fail();
   checkResult(row.forward,bits,target);
   checkResult(row.back,target,bits)
  }
  if(!same(cur.signatures,[...groups]))fail()
 }
 function* run(config,resume=null,interval=0){
  if(resume&&(resume.version!=='MDA-SEARCH/1'||resume.parameters!==JSON.stringify(config)||
    !Number.isInteger(resume.cursor?.next)||resume.rows?.length!==resume.cursor?.next||!(resume.cursor?.next>0&&resume.cursor.next<resume.cursor.queue?.length)))
   throw Error('Ripresa incompatibile con questa ricerca.');
  const c=engine.compile(config),goal=engine.print(engine.concrete(c.goal,c.gens));
  const models=engine.models.filter(m=>m.X.length<=c.modelSize);
  if(resume){checkQueue(config,c,resume);checkSignatures(config,c,resume,models)}
  let features;const cache=resume?structuredClone(resume.rows):[];
  const seen=new Set(cache.map(r=>r.group)),budget={left:resume?.checkBudget??4000000};
  for(const event of engine.run(config,resume?.cursor,interval)){
   const r=event.row;
   if(r){
    const fresh=!seen.has(r.group)&&r.group!==null;
    seen.add(r.group);
    const evidence={};
    for(const [k,l,h] of [['forward',r.formula,goal],['back',goal,r.formula]]){
     const result=r[k];
     if(result.witness)evidence[k]=checker.check(l,h,result.witness,budget);
     else if(l!==h){
      const proof=checker.propositional(l,h);
      if(proof)evidence[k]={status:'tautology',...proof};
     }
    }
    r.evidence=evidence;cache.push(r);
    const values=Object.values(evidence);
    r.conflict=values.some(v=>v.status==='disagreement');
    r.fresh=fresh;
    r.priority=(r.conflict?100:0)+(fresh?8:0)+
      (values.some(v=>v.status==='confirmed')?4:0)+
      (r.count>0&&r.count<r.total?2:0)-(r.group===null?5:0);
   }else if(event.done){
    event.goalFormula=goal;event.verifierVersion='sets-1';
    const suggestions=[];
    for(const row of cache)if(row.evidence.forward?.status==='confirmed'&&!row.conflict){
     features=features||profiles(event.modelSize);
     const hits=repairs(row,event.target,features);
     if(config.pairs===true)hits.push(...pairs(row,event.target,features));
     for(const candidate of hits){
      if(config.pairs===true){
       try{engine.validate(engine.parse('(and '+row.formula+' '+candidate.h+')'))}catch{continue}
      }
      suggestions.push({...candidate,id:row.id});
     }
    }
    event.suggestions=suggestions.sort((a,b)=>b.keep-a.keep);
   }
   if(event.cursor){
    event.checkpoint={version:'MDA-SEARCH/1',parameters:JSON.stringify(config),cursor:event.cursor,
     modelOrder:models.map(m=>m.m.slice()),rows:structuredClone(cache),checkBudget:budget.left};
    delete event.cursor;
   }
   yield event;
  }
 }
 function recommend(rows){
  const root=rows[0];
  if(!root||root.conflict||root.bits.includes('?'))return [];
  const seen=new Set([root.bits]),out=[];
  const confirmed=(r,k)=>r[k]?.witness&&r.evidence?.[k]?.status==='confirmed';
  const score=r=>2*Number(r.bits.includes('0')&&r.bits.includes('1'))+
   Number(!!confirmed(r,'forward'))+Number(!!confirmed(r,'back'));
  const pool=rows.filter(r=>!r.conflict&&!r.bits.includes('?')&&
   (confirmed(r,'forward')||confirmed(r,'back')));
  pool.sort((a,b)=>score(b)-score(a)||a.depth-b.depth||a.id-b.id);
  for(const r of pool)if(!seen.has(r.bits)){
   seen.add(r.bits);out.push(r);
   if(out.length===3)break
  }
  return out
 }
 return {canonical,alphaKey,run,compare,pairs,recommend};
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDAResearch;
