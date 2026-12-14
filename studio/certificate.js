"use strict";
// Only compiler-generated terms, no Lean identifiers interpolated from the user.
function MDALean(engine,checker){
 function term(t,ctx=new Map()){
  if(typeof t==='string')return ctx.get(t);
  const [op,x,y,z]=t;
  if(op==='all'||op==='ex'){
   const v='v'+ctx.size;
   return '('+({X:'pts',S:'subs',O:'opens',C:'closedSets',F:'families'})[y]+'.'+(op==='all'?'all':'any')+
     ' (fun '+v+' => '+term(z,new Map(ctx).set(x,v))+'))';
  }
  const a=term(x,ctx),b=y===undefined?'':term(y,ctx);
  const inf={and:'&&',or:'||',meet:'&&&',join:'|||',eq:'==',same:'==',iff:'=='};
  if(inf[op])return '('+a+' '+inf[op]+' '+b+')';
  if(op==='not')return '(!'+a+')';
  if(op==='imp')return '((!'+a+') || '+b+')';
  if(op==='disj')return '(('+a+' &&& '+b+') == 0)';
  if(op==='sub')return '(('+a+' &&& '+b+') == '+a+')';
  if(op==='@union')return '(unionFamily '+a+')';
  if(op==='in'||op==='@member')return '(Nat.testBit '+b+' '+a+')';
  if(op==='sing')return '(Nat.shiftLeft 1 '+a+')';
  if(op==='open'||op==='closed')return '('+(op==='open'?'opens':'closedSets')+'.contains '+a+')';
  if(!['neg','int','cl'].includes(op))throw Error('Operatore Lean non gestito');
  return '('+({neg:'complMask',int:'inside',cl:'closureMask'})[op]+' '+a+')';
 }
 function certificate(left,right,w){
  if(checker.check(left,right,w).status!=='confirmed')throw Error('Testimone non confermato.');
  return [
   '-- MDA/1. This file checks one finite witness, not the general translation.',
   '-- Left: '+engine.print(engine.validate(engine.parse(left))),
   '-- Right: '+engine.print(engine.validate(engine.parse(right))),
   ...environment(w,term(engine.parse(left)).includes('families.')||term(engine.parse(right)).includes('families.')),
   'def premise : Bool := '+term(engine.parse(left)),
   'def conclusion : Bool := '+term(engine.parse(right)),
   'theorem certificate : (topology && premise && (!conclusion)) = true := by decide',
   '#print axioms certificate','end MDAWitness',''
  ].join('\n')
 }
 function environment(w,family=false){
  if(family&&w.n>3)throw Error('Famiglie limitate a tre punti');
  const mask=w.opens.map(a=>a.reduce((r,k)=>r+(1<<k),0));
  return [
   'namespace MDAWitness','set_option maxHeartbeats 2000000','set_option maxRecDepth 8192',
   'def pts : List Nat := List.range '+w.n,
   'def full : Nat := '+((1<<w.n)-1),
   'def subs : List Nat := List.range (full + 1)',
   ...(family?['def families : List Nat := List.range (2 ^ (full + 1))',
    'def unionFamily (f : Nat) := subs.foldl (fun u b => if f.testBit b then u ||| b else u) 0']:[]),
   'def opens : List Nat := ['+mask.join(', ')+']',
   'def complMask (s : Nat) : Nat := full ^^^ s',
   'def closedSets := opens.map complMask',
   'def inside (s : Nat) := opens.foldl (fun a b => if (b &&& s) == b then a ||| b else a) 0',
   'def closureMask (s : Nat) := complMask (inside (complMask s))',
   'def topology : Bool := opens.contains 0 && opens.contains full &&',
   '  opens.all (fun a => decide (a ≤ full) && opens.all (fun b =>',
   '    opens.contains (a &&& b) && opens.contains (a ||| b)))',
  ]
 }
 return {certificate,environment,translate:source=>term(engine.validate(engine.parse(source)))}
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDALean;
