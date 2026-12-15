'use strict';
// Match the actual concrete syntax, never a finite truth vector.
function MDAFiniteGap(engine,files){
 const canon=s=>engine.print(engine.validate(engine.parse(s)));
 const entry=id=>canon(files.corpus.find(v=>v.id===id).formula);
 const premise=entry('T1');
 const atoms=new Map([[entry('DISC'),'discGap'],[entry('T2'),'t2Gap'],
  ['(all A C (open A))','closedGap'],['(all A O (closed A))','openGap'],
  ['(all A S (closed A))','allClosedGap'],
  ['(all x X (open (sing x)))','pointsGap']]);
 function derive(t){
  if(!Array.isArray(t))return null;
  if(t[0]!=='and'&&t[0]!=='or')return atoms.get(engine.print(t))||null;
  const a=derive(t[1]),b=derive(t[2]);
  return a&&b?'('+(t[0]==='and'?'both':'either')+' '+a+' '+b+')':null
 }
 function match(source){
  const tree=engine.validate(engine.parse(source)),proof=derive(tree);
  if(!proof)return null;
  const conclusion=engine.print(tree);
  return {premise,conclusion,proof,source(){
   const term=MDASyntax(tree);
   const body=['namespace MDAGap','open MDA.Core MDA.General MDA.FiniteGap','universe u',
    'def target : Formula := '+term,
    'example : t1.text = '+JSON.stringify(premise)+' := rfl',
    'example : target.text = '+JSON.stringify(conclusion)+' := rfl',
    'theorem result : Gap.{u} target := '+proof,'#print axioms result','end MDAGap',''].join('\n');
   return ['Core','Separation','Cofinite','General','FiniteGap'].map(name=>
    files[name].replace(/^import [A-Za-z]+$/gm,'')).concat(body).join('\n')
  }}
 }
 function MDASyntax(tree){
  const make=typeof module!=='undefined'&&module.exports?require('./certificate'):MDALean;
  return make(engine,null).syntax(tree)
 }
 return {premise,match}
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDAFiniteGap;
