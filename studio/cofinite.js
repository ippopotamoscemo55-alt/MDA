'use strict';
// Exact closed patterns only. Never transfer an infinite result via a finite signature.
function MDACofinite(engine){
 const atoms=new Map([
  ['(all x X (closed (sing x)))',['closedSingles',true]],
  ['(all x X (open (sing x)))',['openSingles',false]],
  ['(all A S (open A))',['discrete',false]],
  ['(all x X (all y X (ex U O (ex V O (imp (not (eq x y)) (and (in x U) (and (in y V) (disj U V))))))))',['hausdorff',false]]
 ]);
 function visit(t){
  const atom=atoms.get(engine.print(t));
  if(atom)return {lean:'.'+atom[0],value:atom[1]};
  if(!Array.isArray(t))return null;
  const [op,x,y]=t;
  if(op==='not'&&t.length===2){
   const a=visit(x);
   return a&&{lean:'(.neg '+a.lean+')',value:!a.value}
  }
  if(t.length!==3||!['and','or','imp'].includes(op))return null;
  const a=visit(x),b=visit(y);
  if(!a||!b)return null;
  const name={and:'conj',or:'disj',imp:'imp'}[op];
  return {lean:'(.'+name+' '+a.lean+' '+b.lean+')',
   value:op==='and'?a.value&&b.value:op==='or'?a.value||b.value:!a.value||b.value}
 }
 function evaluate(s){try{return visit(engine.parse(s))}catch{return null}}
 function separate(left,right){
  const a=evaluate(left),b=evaluate(right);
  if(!a?.value||b?.value!==false)return null;
  const prior=a.lean==='.closedSingles'&&['.hausdorff','.discrete','.openSingles'].includes(b.lean);
  const quote=s=>JSON.stringify(engine.print(engine.parse(s)));
  const proof='\nopen MDA.Cofinite\ntheorem experiment : Refuted '+quote(left)+' '+quote(right)+
   ' :=\n  ⟨'+a.lean+', '+b.lean+', rfl, rfl, separates '+a.lean+' '+b.lean+' rfl rfl⟩\n#print axioms experiment\n';
  return {left,right,prior,proof,conclusion:b.lean}
 }
 return {evaluate,separate}
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDACofinite;

// A theorem about all valuations, independent of the model's cardinality.
function MDALogic(engine,checker,left,right){
 const proof=checker.propositional(left,right);
 if(!proof)return null;
 const names=proof.atoms.map((_,i)=>'p'+i);
 function lower(t){
  const [op,x,y]=t;
  if(op==='not')return '(!'+lower(x)+')';
  if(op==='imp')return '((!'+lower(x)+') || '+lower(y)+')';
  if(['and','or','iff'].includes(op))
   return '('+lower(x)+' '+({and:'&&',or:'||',iff:'=='})[op]+' '+lower(y)+')';
  const i=proof.atoms.indexOf(engine.print(t));
  if(i<0)throw Error('Atomo non riconosciuto');
  return names[i]
 }
 const expr=lower(['imp',engine.parse(left),engine.parse(right)]);
 return ['-- MDA/1 propositional abstraction',
  '-- Left: '+engine.print(engine.parse(left)),'-- Right: '+engine.print(engine.parse(right)),
  ...proof.atoms.map((s,i)=>'-- '+names[i]+' = '+s),
  'set_option maxHeartbeats 2000000',
  'theorem general : ∀ '+names.join(' ')+' : Bool, '+expr+' = true := by decide',
  '#print axioms general',''].join('\n')
}
if(typeof module!=='undefined'&&module.exports)module.exports.logic=MDALogic;
