'use strict';
// All variable names are validated MDA identifiers, quoted by the Studio emitter.
// No proof script or Lean syntax is accepted from a campaign.
const engine=require('../studio/engine')([]);
const {syntax}=require('../studio/certificate')(engine);
const {canonical}=require('../studio/research')(engine);
const parse=s=>engine.validate(engine.parse(s));
const text=engine.print;
const bases=[
 ['small','(all x X (all y X (eq x y)))','have hd : MDA.Discrete s := small s (fun a b => Option.some.inj (H a trivial b trivial))'],
 ['discrete','(all A S (open A))','have hd : MDA.Discrete s := fun A => H A trivial'],
 ['allClosed','(all A S (closed A))','have hd : MDA.Discrete s := allClosed s (fun A => H A trivial)'],
 ['clopen','(all A O (closed A))','have hc : ∀ A, s.opens A → s.opens (fun x => ¬ A x) := H'],
 ['dual','(all A C (open A))','have hc : ∀ A, s.opens A → s.opens (fun x => ¬ A x) := dual s H']
].map(([rule,f,line])=>({rule,key:canonical(f),line}));
function facts(t,source='hp') {
  if(t[0]==='and')return facts(t[1],source+'.1').concat(facts(t[2],source+'.2'));
  const key=canonical(text(t));
  return bases.filter(f=>f.key===key).map(({rule,line})=>({rule,line:line.replace(/\bH\b/g,source)}));
}
const reduce='simp only [holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false]';
function plan(a,b) {
  // The profile search only suggests pairs. Check both ASTs by conversion
  // against the pre-proved equivalence in the generated Lean theorem.
  if((a[0]==='and'&&b[0]==='ex')||(a[0]==='ex'&&b[0]==='and')){
    const forward=a[0]==='and',point=forward?b:a;
    const cover=require('../studio/corpus.json').find(c=>c.id==='COVER_ONE');
    if(cover && text(forward?a:b)===text(parse(cover.formula))&&point[2]==='X'&&
        point[3][0]==='all'&&['O','C'].includes(point[3][2])){
      const lemma=point[3][2]==='C'?'MDA.CoverPoint.closedSpec s':
        '(MDA.CoverPoint.coverSpec s).trans (MDA.CoverPoint.reduce s)';
      const simp='simp [holds, atom, allowed, Value, extend, update, initial, denote]';
      return {method:'transfer',bridge:'cover-point',steps:[
        ...(forward?['obtain ⟨x,hx⟩ := ('+lemma+').mp h',simp]:
          [simp+' at hp','obtain ⟨x,hx⟩ := hp','apply And.right (a := MDA.CoverPoint.cover.ok (fun _ => none) = true)',
           'apply ('+lemma+').mpr']),
        'refine ⟨x,?_⟩','intro U hu','have hlocal := hx U hu',
        'first | (intro hux y; exact Classical.byContradiction (fun n => (hlocal.mpr ⟨y,n⟩) hux)) | (intro hux y hy; exact hux (hlocal.mpr ⟨y,hy⟩)) | grind']};
    }
  }
  const available=facts(a), context=new Map(), intros=[];
  let t=b;
  while(t[0]==='all'){
    const i=context.size;
    context.set(t[1],{dom:t[2],proof:'h'+i});
    intros.push('v'+i,'h'+i);t=t[3];
  }
  const intro=intros.length?['intro '+intros.join(' ')]:[];
  function search(u,closed,mode) {
    const wrap=(tactic,children=[])=>children.some(x=>!x)?null:[tactic,...children.flat()];
    const c=context.get(u);
    if(c && c.dom===(closed?'C':'O'))return wrap('exact '+c.proof);
    if(mode==='discrete')return wrap('apply hd');
    if(u[0]==='neg') return closed
      ? wrap('apply doubleNeg s',[search(u[1],false,mode)])
      : search(u[1],true,mode);
    if(u[0]==='int'&&!closed)return wrap('apply interior s');
    if(u[0]==='cl'&&closed)return wrap('apply closure s');
    if(u[0]==='meet'||u[0]==='join') {
      const rule=closed?(u[0]==='meet'?'closedMeet s':'closedJoin s'):(u[0]==='meet'?'s.inter':'both s');
      const step=wrap('apply '+rule,[search(u[1],closed,mode),search(u[2],closed,mode)]);
      if(step)return step;
    }
    if(mode==='clopen'){
      const simpler=search(u,!closed,'none');
      if(simpler)return wrap(closed?'apply hc':'apply unflip s hc',[simpler]);
    }
    return null;
  }
  function goal(v,mode) {
    if(v[0]==='and'){
      const children=v.slice(1).map(w=>goal(w,mode));
      return children.every(Boolean)?['constructor',...children.flat()]:null;
    }
    if(v[0]==='open'||v[0]==='closed')return search(v[1],v[0]==='closed',mode);
    return null;
  }
  for(const f of [null,...available]){
    const mode=!f?'none':['small','discrete','allClosed'].includes(f.rule)?'discrete':'clopen';
    const steps=goal(t,mode);
    if(steps)return {method:'topology',bridge:f?.rule??null,
      steps:[...(f?[f.line]:[]),...intro,reduce,...steps]};
  }
  if(t[0]==='imp'&&t[1][0]==='sub'&&t[2][0]==='sub'){
    const [,l,r]=t[2];
    let x=l,y=r;
    const steps=[];
    while(Array.isArray(x)&&x[0]===y[0]&&['cl','int'].includes(x[0])){
      steps.push('apply '+(x[0]==='cl'?'kMono':'iMono')+' s');
      x=x[1];y=y[1];
    }
    if(text(x)===text(t[1][1])&&text(y)===text(t[1][2]))
      return {method:'monotone',steps:[...intro,reduce,'intro hsub',...steps,'exact hsub']};
  }
  if(t[0]==='sub'){
    // Project the appropriate implication of a fixed-point equivalence.
    for(const reverse of [false,true]){
      const x=t[reverse?2:1],y=t[reverse?1:2];
      if(!Array.isArray(x)||typeof y!=='string'||x[1]!==y)continue;
      const c=context.get(y);
      const lemma=x[0]==='int'&&c?.dom==='O'?'openFixed':
        x[0]==='cl'&&c?.dom==='C'?'closedFixed':null;
      if(lemma)return {method:'fixed-inclusion',steps:[...intro,reduce,'intro z',
        'exact (('+lemma+' s _).mp '+c.proof+' z).'+(reverse?'mp':'mpr')]};
    }
    const order=require('./order').inclusion(t,context);
    if(order)return {...order,steps:[...intro,...order.steps]};
    const [,l,r]=t,steps=[];
    let x=l,y=r;
    while(Array.isArray(x)&&x[0]==='int'){steps.push('replace hh := iSub s _ _ hh');x=x[1]}
    while(Array.isArray(y)&&y[0]==='cl'){steps.push('apply kExt s');y=y[1]}
    if(text(x)===text(y))return {method:'inclusion',steps:[...intro,reduce,'intro z hh',...steps,'exact hh']};
  }
  if(t[0]==='imp' && t[1][0]==='all' && t[2][0]==='same'){
    const rule=t[2][1][0]==='int'?'iFull':'kEmpty';
    return {method:'extreme',steps:[...intro,
      'simp [holds, atom, denote, extend, update, initial, allowed, Value]',
      'exact '+rule+' s _']};
  }
  if(t[0]==='iff'&&t[1][0]==='and'&&t[2][0]==='and')
    return {method:'fixed',steps:[...intro,reduce,'exact and_congr (openFixed s _) (closedFixed s _)']};
  if(t[0]==='iff'&&t[1][0]==='open')
    return {method:'isolated',steps:[...intro,
      'simp [holds, atom, denote, extend, update, initial, allowed, Value]',
      'exact isolated s _']};
  if(t[0]==='iff'&&t[1][0]==='in'&&t[2][0]==='not')
    return {method:'dual',steps:[...intro,
      'simp [holds, atom, dI, dK, dN, dV, extend, update, initial, allowed, Value, iDual]']};
  if(t[0]==='iff'&&t[1][0]==='in'&&['cl','int'].includes(t[1][2][0]))
    return {method:'neighborhood',steps:[...intro,
      'simp [holds, atom, denote, extend, update, initial, allowed, Value] <;> grind']};
  if(t[0]==='same'){
    const op=require('./operators').equality(t,context);
    if(op)return {...op,steps:[...intro,...op.steps]};
    for(const reverse of [false,true]){
      const x=t[reverse?2:1],y=t[reverse?1:2];
      if(!Array.isArray(x)||typeof y!=='string'||x[1]!==y)continue;
      const c=context.get(y);
      const fixed=x[0]==='int'&&c?.dom==='O'?'openFixed':
        x[0]==='cl'&&c?.dom==='C'?'closedFixed':null;
      if(fixed){
        const lemma='(('+fixed+' s _).mp '+c.proof+' z)';
        return {method:'fixed-binder',steps:[...intro,reduce,'intro z','exact '+lemma+(reverse?'':'.symm')]};
      }
    }
  }
  if(['same','sub','disj'].includes(t[0])){
    // Search only. A failed normalization has no semantic status.
    return {method:'normalize',steps:[...intro,reduce+' <;> first | solve | simp [iId, kId, iMeet, kJoin] <;> grind | simp [iDual, kId, kJoin] <;> grind | grind']};
  }
  if(b[0]==='all'&&b[2]==='F')
    return {method:'library',steps:['first | exact (openUnion_valid s).2 | exact (coverDef_valid s).2 | exact (basis_valid s).2']};
  return null;
}
// Quantified subformulas are closed opaque propositions at this level.
// The truth table proposes a rule. Lean proves it on arbitrary Props and
// checks that its instantiation is definitionally the requested implication.
function propositional(a,b){
  const decision=require('../studio/checker')(engine).propositional(text(a),text(b));
  if(!decision)return null;
  const atoms=new Map(),symbols={and:'∧',or:'∨',iff:'↔',imp:'→'};
  function prop(t){
    if(t[0]==='not')return '(¬ '+prop(t[1])+')';
    if(Object.hasOwn(symbols,t[0]))return '('+prop(t[1])+' '+symbols[t[0]]+' '+prop(t[2])+')';
    const key=text(t);
    if(!atoms.has(key))atoms.set(key,{name:'p'+atoms.size,term:syntax(t)});
    return atoms.get(key).name;
  }
  const statement=prop(a)+' → '+prop(b);
  const vars=[...atoms.values()];
  const args=vars.map(p=>'(holds s (initial X) '+p.term+')').join(' ');
  return {method:'propositional',bridge:'opaque',cases:decision.cases,steps:[
    'have rule : ∀ ('+vars.map(p=>p.name).join(' ')+' : Prop), '+statement+' := by',
    '  intros',
    '  grind',
    'exact rule '+args+' hp']};
}
// Transport along one or more matching outer binders. Never infer that X
// is inhabited. The binder names and the whole remaining body must agree.
function transport(a,b){
  const steps=[],changes=[];
  let source='hp',i=0;
  while(text(a)!==text(b)){
    if(!['all','ex'].includes(a[0])||!['all','ex'].includes(b[0])||a[1]!==b[1])return null;
    const [,name,d]=a, target=b[2], v='w'+i, h='hv'+i, p='body'+i;
    const restrict=d==='S'&&['O','C'].includes(target);
    const widen=target==='S'&&['O','C'].includes(d);
    if(a[0]==='all'&&b[0]==='all'&&(d===target||restrict)){
      steps.push('intro '+v+' '+h,'have '+p+' := '+source+' '+v+' '+(restrict?'trivial':h));
    }else if(a[0]==='ex'&&b[0]==='ex'&&(d===target||widen)){
      steps.push('obtain ⟨'+v+', '+h+', '+p+'⟩ := '+source,
        'refine ⟨'+v+', '+(widen?'trivial':h)+', ?_⟩');
    }else if(a[0]==='all'&&b[0]==='ex'&&
        ((d===target&&['O','C','S','F'].includes(d))||restrict||widen)){
      const type=d==='F'?'(X → Prop) → Prop':'X → Prop';
      const domain=d==='S'?target:d;
      steps.push('let '+v+' : '+type+' := fun _ => False');
      if(domain==='C')steps.push('have '+h+' : s.opens (fun _ : X => ¬ False) := by simpa using s.total');
      const ok=domain==='O'?'s.empty':domain==='C'?h:'trivial';
      steps.push('refine ⟨'+v+', '+(target==='S'?'trivial':ok)+', ?_⟩',
        'have '+p+' := '+source+' '+v+' '+(d==='S'?'trivial':ok));
    }else return null;
    if(a[0]!==b[0]||d!==target)changes.push({depth:i,name,from:[a[0],d],to:[b[0],target]});
    source=p;i++;a=a[3];b=b[3];
  }
  if(!changes.length)return null;
  return {method:'binder',bridge:'domain-transport',changes,steps:[...steps,'exact '+source]};
}
function generate(left,right,index=0) {
  if(!Number.isSafeInteger(index)||index<0)throw Error('Indice');
  const a=parse(left),b=parse(right),proof=transport(a,b)||plan(a,b)||propositional(a,b);
  if(!proof)return null;
  const name='result'+index;
  const universal=!proof.bridge;
  const source=[
    'namespace Case'+index,
    'def premise : Formula := '+syntax(a),
    'def conclusion : Formula := '+syntax(b),
    'theorem '+name+' : premise.text = '+JSON.stringify(text(a))+' ∧',
    '    conclusion.text = '+JSON.stringify(text(b))+' ∧',
    '    premise.ok (fun _ => none) = true ∧',
    '    ∀ {X : Type u} (s : MDA.Space X), '+(universal?'':'satisfies s premise → ')+'satisfies s conclusion := by',
    '  refine ⟨rfl, rfl, by decide, ?_⟩',
    ...(universal?['  intro X s']:['  intro X s h','  have hp := h.2','  unfold premise at hp']),
    '  refine ⟨by decide, ?_⟩',
    '  unfold conclusion',
    ...proof.steps.map(l=>'  '+l),
    '#print axioms '+name,
    'end Case'+index
  ].join('\n');
  return {left:text(a),right:text(b),universal,proof,source};
}
const header='import Discovery\nimport OperatorOrder\nimport CoverPoint\nopen MDA.Core MDA.General MDA.Discovery\nuniverse u\n';
module.exports={generate,header};
