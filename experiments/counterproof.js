'use strict';
// Generate a Transfer.reject application from the same concrete syntax as Studio.
const e=require('../studio/engine')(require('../studio/spaces.json'));
const checker=require('../studio/checker')(e);
const emitter=require('../studio/certificate')(e,checker);
function refute(left,right,index=0) {
  if(!Number.isSafeInteger(index)||index<0)throw Error('Indice');
  const a=e.validate(e.parse(left)),b=e.validate(e.parse(right));
  for(const m of e.models){
    if(m.X.length>3)continue;
    const witness={n:m.X.length,opens:m.O.map(o=>m.X.filter(x=>o & (1<<x)))};
    if(checker.check(left,right,witness).status!=='confirmed')continue;
    const raw=emitter.certificate(left,right,witness);
    const start=raw.indexOf('namespace MDAWitness\n');
    if(start<0)throw Error('Formato inatteso del certificato');
    const source=['namespace Case'+index,raw.slice(start),'open MDAWitness',
      'theorem result'+index+' : ¬ (∀ (X : Type) (s : MDA.Space X),',
      '    satisfies s premise → satisfies s conclusion) := MDA.Transfer.reject certificate',
      '#print axioms result'+index,'end Case'+index].join('\n');
    return {left:e.print(a),right:e.print(b),witness,source,
      proof:{method:'finite-transfer'},universal:false};
  }
  // A named infinite model is available for this exact AST. Lean checks
  // definitional equality with the fixed statement, even if the corpus changes.
  const local=require('../studio/corpus.json').find(c=>c.id==='LCONN');
  if(local && e.print(a)==='(all x X (eq x x))' && e.print(b)===e.print(e.parse(local.formula))){
    const source=['namespace Case'+index,
      'def premise : Formula := '+emitter.syntax(a),
      'def conclusion : Formula := '+emitter.syntax(b),
      'theorem result'+index+' : premise.text = '+JSON.stringify(e.print(a))+' ∧',
      '    conclusion.text = '+JSON.stringify(e.print(b))+' ∧',
      '    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s premise → satisfies s conclusion) := by',
      '  refine ⟨rfl,rfl,?_⟩',
      '  intro h',
      '  apply MDA.LocalConnection.counterexample',
      '  apply h Nat MDA.LocalConnection.sequence',
      '  exact ⟨by decide,fun _ _ => rfl⟩',
      '#print axioms result'+index,'end Case'+index].join('\n');
    return {left:e.print(a),right:e.print(b),witness:{kind:'convergent-sequence'},
      source,proof:{method:'infinite-transfer'},universal:false};
  }
  return require('./cofinite_proof')(a,b,index);
}
module.exports=refute;
