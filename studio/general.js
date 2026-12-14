'use strict';
// Reconstruct the same closed theorem in the browser and the local service.
function MDAGeneral(engine,files,left,right){
 const canon=s=>engine.print(engine.validate(engine.parse(s)));
 const entry=id=>canon(files.corpus.find(v=>v.id===id).formula);
 const a=canon(left),b=canon(right);
 let claim,proof;
 if(a===entry('T2')&&b===entry('T1')){
  claim='satisfies s t2 → satisfies s t1';proof='separation'
 }else if(a===b){
  const found=[['OPEN_UNION','openUnion'],['COVER_DEF','coverDef'],['BASE_CRITERION','basis']]
   .find(([id])=>entry(id)===a);
  if(!found)return null;
  claim='satisfies s '+found[1];proof=found[1]+'_valid'
 }else return null;
 const general=files.General.replace(/^import (Core|Separation|Cofinite)$/gm,'');
 const names={T1:'t1',T2:'t2',DISC:'discrete',OPEN_UNION:'openUnion',COVER_DEF:'coverDef',BASE_CRITERION:'basis'};
 return [files.Core,files.Separation,files.Cofinite,general,'namespace MDA.General',
  ...Object.entries(names).map(([id,f])=>'example : '+f+'.text = '+JSON.stringify(entry(id))+' := rfl'),
  'universe w','theorem selected {X : Type w} (s : MDA.Space X) : '+claim+' := '+proof+' s',
  '#print axioms selected','end MDA.General',''].join('\n')
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDAGeneral;
