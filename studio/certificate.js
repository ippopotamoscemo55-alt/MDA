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
 // Independent Lean renderer, scope checker and evaluator bind both canonical inputs.
 function syntax(t){
  const [op,x,y,z]=t,Q=JSON.stringify;
  if(op==='all'||op==='ex')
   return '('+(op==='all'?'.univ':'.exist')+' '+Q(x)+' .'+y+' '+syntax(z)+')';
  const logic={not:'neg',and:'conj',or:'disj',imp:'imp',iff:'iff'};
  if(Object.hasOwn(logic,op))return '(.'+logic[op]+' '+t.slice(1).map(syntax).join(' ')+')';
  function set(a){
   if(typeof a==='string')return '(.var '+Q(a)+')';
   if(a[0]==='sing'||a[0]==='@union')return '('+(a[0]==='sing'?'.sing':'.unionF')+' '+Q(a[1])+')';
   return '(.'+(a[0]==='int'?'interior':a[0])+' '+a.slice(1).map(set).join(' ')+')'
  }
  const name={in:'mem','@member':'member',open:'opened'}[op]||op;
  const args=op==='eq'?[Q(x),Q(y)]:op==='in'?[Q(x),set(y)]:op==='@member'?[set(x),Q(y)]:t.slice(1).map(set);
  return '(.atom (.'+name+' '+args.join(' ')+'))'
 }
 function certificate(left,right,w){
  if(checker.check(left,right,w).status!=='confirmed')throw Error('Testimone non confermato.');
  const a=engine.validate(engine.parse(left)),b=engine.validate(engine.parse(right));
  const mask=w.opens.map(xs=>xs.reduce((u,i)=>u|(1<<i),0));
  const core=typeof FORMAL!=='undefined'?FORMAL.Core:require('node:fs').readFileSync(require('node:path').join(__dirname,'lean/Core.lean'),'utf8');
  return [core,'namespace MDAWitness','open MDA.Core',
   'set_option maxHeartbeats 4000000','set_option maxRecDepth 8192',
   'def model : Space := ⟨'+w.n+', ['+mask.join(', ')+']⟩',
   'def premise : Formula := '+syntax(a),
   'def conclusion : Formula := '+syntax(b),
   'theorem certificate : Refuted model premise conclusion '+JSON.stringify(engine.print(a))+' '+JSON.stringify(engine.print(b))+' :=',
   '  refute model premise conclusion _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)',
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
 function dependencies(decision=false){
  const modules=['Masks','Families','Extensional','Separation','Cofinite','General','Encoding','Transfer'];
  if(decision){modules.unshift('Core');modules.push('Decision')}
  return modules.map(name=>{
   const text=typeof FORMAL!=='undefined'?FORMAL[name]:
    require('node:fs').readFileSync(require('node:path').join(__dirname,'lean/'+name+'.lean'),'utf8');
   return text.replace(/^import [A-Za-z]+$/gm,'')
  });
 }
 function decision({index,n,opens,source,value},onlyBody=false){
  if(!Number.isInteger(index)||index<0||index>=engine.models.length||typeof value!=='boolean')throw Error('Esito o modello assente.');
  const m=engine.models[index];
  if(n!==m.X.length||!Array.isArray(opens)||m.O.length!==opens.length||!m.O.every((a,k)=>a===opens[k]))throw Error('Modello diverso da quello selezionato.');
  const f=engine.validate(engine.parse(source));
  if(engine.print(f)!==source||n>3&&engine.compile({source,depth:0,size:n,max:1}).familyMode)throw Error('Formula non canonica o fuori dominio.');
  const body=['namespace MDAResult','open MDA.Core MDA.Decision',
   'set_option maxHeartbeats 4000000','set_option maxRecDepth 8192',
   'def model : Space := ⟨'+m.X.length+', ['+m.O.join(', ')+']⟩',
   'def formula : Formula := '+syntax(f),
   'def claim : Claim := ⟨'+n+', ['+opens.join(', ')+'], '+JSON.stringify(source)+', '+value+'⟩',
   'theorem result : Exact model formula claim :=',
   '  (MDA.Decision.correct model formula claim).mp (by decide)',
   '#print axioms result','end MDAResult',''].join('\n');
  return onlyBody?body:[...dependencies(true),body].join('\n')
 }
 function transfer(left,right,w){
  return [certificate(left,right,w),...dependencies(),'namespace MDAWitness',
   'theorem refutation : ¬ (∀ (X : Type) (t : MDA.Space X),',
   '    MDA.General.satisfies t premise → MDA.General.satisfies t conclusion) :=',
   '  MDA.Transfer.reject certificate',
   '#print axioms refutation','end MDAWitness',''].join('\n')
 }
 return {certificate,transfer,decision,syntax,environment,translate:source=>term(engine.validate(engine.parse(source)))}
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDALean;
