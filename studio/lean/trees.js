'use strict';
// Shared deterministic tree generators for the conformance tests.
const Q=JSON.stringify;
module.exports=function(){
function tree(t){
 if(typeof t==='string')return '(.leaf '+Q(t)+')';
 if(!Array.isArray(t)||typeof t[0]!=='string'||t.length<2||t.length>4)return '.other';
 return '(.n'+(t.length-1)+' '+Q(t[0])+' '+t.slice(1).map(tree).join(' ')+')';
}
// Deterministic pseudo-random trees, valid and invalid.
let seed=12345;const rnd=n=>(seed=(seed*1103515245+12345)%2147483648)%n;
const ops=['and','or','imp','iff','not','in','eq','sub','disj','same','open','closed','cl','int','neg','meet','join','sing','@member','@union','all','ex','foo'];
const names=['x','y','A','B','f','X'],doms=['X','S','O','C','F','Z'];
function random(d){
 if(d>4||rnd(4)===0)return names[rnd(names.length)];
 const op=ops[rnd(ops.length)];
 if(op==='all'||op==='ex')return [op,names[rnd(names.length)],doms[rnd(doms.length)],random(d+1)];
 const n=1+rnd(3);return [op,...Array.from({length:n},()=>random(d+1))];
}
// Typed generator: well-scoped trees, then single mutations near the boundary.
function typed(want,ctx,d){
 const of=k=>[...ctx].filter(([,v])=>v===k).map(([x])=>x);
 const pick=a=>a[rnd(a.length)];
 if(want==='p')return of('X').length?pick(of('X')):null;
 if(want==='f')return of('F').length?pick(of('F')):null;
 if(want==='s'){
  const sets=[...of('S'),...of('O'),...of('C')];
  const c=rnd(d>3?2:6);
  if(c===0&&sets.length)return pick(sets);
  if(c===1&&of('X').length)return ['sing',pick(of('X'))];
  if(c===2)return [pick(['cl','int','neg']),typed('s',ctx,d+1)||['sing','x0']];
  if(c===3&&of('F').length)return ['@union',pick(of('F'))];
  if(c===4)return [pick(['meet','join']),typed('s',ctx,d+1)||'A',typed('s',ctx,d+1)||'A'];
  return sets.length?pick(sets):(of('X').length?['sing',pick(of('X'))]:null);
 }
 if(d>6){const w='w'+d;return ctx.has(w)?['not',['open',['sing',w]]]:['all',w,'X',['eq',w,w]]}
 const c=rnd(d>3?3:8);
 if(c===0||ctx.size===0){
  const x='v'+d+rnd(3);if(ctx.has(x))return typed('b',ctx,d+1);
  const k=pick(['X','S','O','C','F']);
  return [pick(['all','ex']),x,k,typed('b',new Map(ctx).set(x,k),d+1)];
 }
 if(c===1&&of('X').length>0)return ['eq',typed('p',ctx,d),typed('p',ctx,d)];
 if(c===2&&of('X').length>0){const s=typed('s',ctx,d+1);if(s)return ['in',typed('p',ctx,d),s]}
 if(c===3){const s=typed('s',ctx,d+1);if(s)return [pick(['open','closed']),s]}
 if(c===4){const a=typed('s',ctx,d+1),b=typed('s',ctx,d+1);if(a&&b)return [pick(['sub','disj','same']),a,b]}
 if(c===5&&of('F').length){const s=typed('s',ctx,d+1);if(s)return ['@member',s,pick(of('F'))]}
 if(c===6)return ['not',typed('b',ctx,d+1)];
 return [pick(['and','or','imp','iff']),typed('b',ctx,d+1),typed('b',ctx,d+1)];
}
function mutate(t){
 if(typeof t==='string')return pick2([t,'zz','X','all']);
 const u=[...t],i=rnd(u.length);
 if(i===0)u[0]=pick2(['and','in','eq','sub','meet','sing','not','all','ex','open']);
 else u[i]=rnd(3)?mutate(u[i]):pick2(['x','v00','A',['sing','v00']]);
 return u;
}
function pick2(a){return a[rnd(a.length)]}
return {random,typed,mutate,tree};
};
