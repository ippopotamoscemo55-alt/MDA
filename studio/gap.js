'use strict';
// Match the actual concrete syntax, never a finite truth vector.
function MDAFiniteGap(engine,files){
 const canon=s=>engine.print(engine.validate(engine.parse(s)));
 const entry=id=>canon(files.corpus.find(v=>v.id===id).formula);
 const premise=entry('T1');
 const make=typeof module!=='undefined'&&module.exports?require('./certificate'):MDALean;
 const {alphaKey,syntax}=make(engine,null);
 const splitOpens='(imp (ex x X (ex y X (not (eq x y)))) (ex U O (ex V O (and (ex x X (in x U)) (and (ex y X (in y V)) (disj U V))))))';
 const atoms=new Map([[splitOpens,'splitGap'],[entry('DISC'),'discGap'],[entry('T2'),'t2Gap'],
  ['(all A C (open A))','closedGap'],['(all A O (closed A))','openGap'],
  ['(all A S (closed A))','allClosedGap'],
  ['(all x X (open (sing x)))','pointsGap']].map(([source,proof])=>[alphaKey(engine.parse(source)),{source,proof}]));
 function derive(t){
  if(!Array.isArray(t))return null;
  if(t[0]!=='and'&&t[0]!=='or')return atoms.get(alphaKey(t))||null;
  const a=derive(t[1]),b=derive(t[2]);
  return a&&b?{proof:'('+(t[0]==='and'?'both':'either')+' '+a.proof+' '+b.proof+')',
   source:'('+t[0]+' '+a.source+' '+b.source+')'}:null
 }
 function match(source){
  const tree=engine.validate(engine.parse(source)),hit=derive(tree);
  if(!hit)return null;
  const proof=hit.proof;
  const conclusion=engine.print(tree);
  return {premise,conclusion,proof,reference:hit.source,source(){
   const term=syntax(tree);
   const body=['namespace MDAGap','set_option maxRecDepth 8192','open MDA.Core MDA.General MDA.FiniteGap','universe u',
    'def target : Formula := '+term,
    'example : t1.text = '+JSON.stringify(premise)+' := rfl',
    'example : target.text = '+JSON.stringify(conclusion)+' := rfl',
    'def referenceFormula : Formula := '+syntax(engine.parse(hit.source)),
    'theorem result : Gap.{u} target := by',
    '  have base : Gap.{u} referenceFormula := '+proof,
    '  refine ⟨?_, base.2.1, ?_⟩',
    '  · intro Y m hf ht',
    '    exact ⟨by decide, (base.1 m hf ht).2⟩',
    '  · intro h',
    '    exact base.2.2 ⟨by decide, h.2⟩','theorem requiresInfinite {Y : Type u} (m : MDA.Space Y)',
    '    (ht : satisfies m t1) (hf : ¬ satisfies m target) : ¬ Enumerated Y :=',
    '  infiniteOfFailure m result ht hf',
    '#print axioms requiresInfinite','#print axioms result','end MDAGap',''].join('\n');
   return ['Core','Separation','Cofinite','General','FiniteGap'].map(name=>
    files[name].replace(/^import [A-Za-z]+$/gm,'')).concat(body).join('\n')
  }}
 }
 return {premise,match,splitOpens}
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDAFiniteGap;
