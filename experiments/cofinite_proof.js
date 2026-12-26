'use strict';
// Evaluate a fragment on cofinite Nat. A proposed separation is consumed
// only after checking both concrete syntax trees in General.holds.
const engine=require('../studio/engine')([]);
const {syntax}=require('../studio/certificate')(engine);
const connectives={
  and:['∧',(a,b)=>a&&b],or:['∨',(a,b)=>a||b],
  imp:['→',(a,b)=>!a||b],iff:['↔',(a,b)=>a===b]
};
function atom(t){
  const [q,x,d,b]=t;
  if(!['all','ex'].includes(q))return;
  const all=q==='all';
  if(d==='S'&&all&&b[0]==='open'&&b[1]===x)
    return [false,'intro h; exact infinite_counterexample.2.1 ⟨by decide, h⟩'];
  if(engine.print(t)==='(all x X (all y X (ex U O (ex V O (imp (not (eq x y)) (and (in x U) (and (in y V) (disj U V))))))))')
    return [false,'intro h; exact infinite_counterexample.2.2 ⟨by decide, h⟩'];
  if(d!=='X'||!['open','closed'].includes(b[0])||b[1][0]!=='sing'||b[1][1]!==x)return;
  if(b[0]==='closed')return [true,all?
    'intro n _; simpa [holds, atom, denote, extend, update, cofinite, eq_comm] using MDA.Cofinite.closedSingle n':
    'refine ⟨(0 : Nat), trivial, ?_⟩; simpa [holds, atom, denote, extend, update, cofinite, eq_comm] using MDA.Cofinite.closedSingle 0'];
  return [false,(all?'intro h; have hn := h (0 : Nat) trivial; apply MDA.Cofinite.notOpenSingle 0':
    'rintro ⟨n, _, hn⟩; apply MDA.Cofinite.notOpenSingle n')+
    '; simpa [holds, atom, denote, extend, update, cofinite, eq_comm] using hn'];
}
module.exports=function cofinite(a,b,index){
  const facts=new Map(),steps=[];
  function evalTree(t){
    if(t[0]==='not'){
      const x=evalTree(t[1]);
      return x&&{v:!x.v,p:'(¬ '+x.p+')'};
    }
    if(Object.hasOwn(connectives,t[0])){
      const [op,f]=connectives[t[0]],x=evalTree(t[1]),y=evalTree(t[2]);
      return x&&y&&{v:f(x.v,y.v),p:'('+x.p+' '+op+' '+y.p+')'};
    }
    const key=engine.print(t);
    if(facts.has(key))return facts.get(key);
    const r=atom(t);
    if(!r)return;
    const [v,proof]=r,i=facts.size,p='p'+i;
    steps.push('  let '+p+' : Prop := holds cofinite (initial Nat) '+syntax(t),
      '  have h'+i+' : '+(v?'':'¬ ')+p+' := by','    unfold '+p,'    '+proof);
    facts.set(key,{v,p});
    return {v,p};
  }
  const x=evalTree(a),y=evalTree(b);
  if(!x?.v||y?.v!==false)return null;
  const left=engine.print(a),right=engine.print(b);
  const source=['namespace Case'+index,'def premise : Formula := '+syntax(a),
    'def conclusion : Formula := '+syntax(b),
    'theorem result'+index+' : premise.text = '+JSON.stringify(left)+' ∧',
    '    conclusion.text = '+JSON.stringify(right)+' ∧',
    '    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s premise → satisfies s conclusion) := by',
    '  refine ⟨rfl,rfl,?_⟩','  intro h',...steps,
    '  have contra : '+x.p+' → '+y.p+' := fun hp => (h Nat cofinite ⟨by decide,hp⟩).2',
    '  grind','#print axioms result'+index,'end Case'+index].join('\n');
  return {left,right,source,witness:{kind:'cofinite-N'},universal:false,proof:{method:'infinite-cofinite'}};
};
