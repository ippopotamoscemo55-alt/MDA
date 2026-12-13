"use strict";
// Evidence is attached to a *direction*, independent of any editorial verdict.
function MDAResearch(engine,checker){
 function canonical(source){
  function visit(t,scope){
   if(typeof t==='string')return 'v'+scope.lastIndexOf(t);
   if(t[0]==='all'||t[0]==='ex')return [t[0],t[2],visit(t[3],scope.concat(t[1]))];
   return [t[0],...t.slice(1).map(x=>visit(x,scope))];
  }
  return JSON.stringify(visit(engine.validate(engine.parse(source)),[]));
 }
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
 function* run(config){
  const c=engine.compile(config),goal=engine.print(engine.concrete(c.goal,c.gens));
  let features;const cache=[];
  const seen=new Set(),budget={left:4000000};
  for(const event of engine.run(config)){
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
     features=features||profiles(config.size);
     for(const candidate of repairs(row,event.target,features))suggestions.push({...candidate,id:row.id});
    }
    event.suggestions=suggestions.sort((a,b)=>b.keep-a.keep);
   }
   yield event;
  }
 }
 return {canonical,run};
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDAResearch;
