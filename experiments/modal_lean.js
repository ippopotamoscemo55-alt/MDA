'use strict';
// No Lean fragments from the caller. Names in the input are only emitted
// inside the ordinary MDA syntax representation, with its text equality check.
const engine=require('../studio/engine')([]);
const {syntax}=require('../studio/certificate')(engine);
const {solve,compile,bits}=require('./modal');
const header='import Modal\nopen MDA.Core MDA.General MDA.Discovery MDA.Modal\nuniverse u\n';
const reduce='holds, atom, dI, dK, dM, dJ, dV, dN, extend, update, initial, if_true, if_false, decide_true, decide_false, dualBox';
function atomName(t){return (t[0]==='var'?'v':'b')+t[1]}
function expr(t,x){
  const [op,a,b]=t;
  if(op==='var'||op==='box')return x?'('+atomName(t)+' '+x+')':atomName(t);
  if(op==='not')return '(¬ '+expr(a,x)+')';
  const sep={and:'∧',or:'∨',iff:'↔',imp:'→'}[op];
  if(!sep)throw Error('Connettivo non ammesso');
  return '('+expr(a,x)+' '+sep+' '+expr(b,x)+')';
}
function guard(mask,x){
  return bits(mask).reduce((s,i)=>'('+s+' ∧ '+expr(['box',i],x)+')','True');
}
function positive(c,proof){
  const lines=['  refine ⟨by decide, ?_⟩','  intro X s','  refine ⟨by decide, ?_⟩','  unfold conclusion'];
  const names=c.vars.map((_,i)=>'v'+i).concat(c.boxes.map((_,i)=>'b'+i));
  const prem=c.premises.map((_,i)=>'h'+i);
  lines.push('  intro '+c.vars.map((_,i)=>'v'+i+' d'+i).concat(prem).join(' '));
  lines.push('  simp only ['+reduce+', openTest] at '+prem.concat('⊢').join(' '));
  for(const [i,t] of c.boxes.entries())lines.push('  let b'+i+' : X → Prop := I s (fun z => '+expr(t,'z')+')');
  const get=id=>proof.rules.find(r=>r.id===id);
  function local(deps,result,extra){
    const hypotheses=[],args=names.map(n=>'('+n+' x)');
    for(const h of c.conditions){
      hypotheses.push(expr(h.expr));
      args.push(h.path?'('+h.path+' x)':'((openTest s _).mp d'+h.binder+' x)');
    }
    for(const [i,t] of c.boxes.entries()){
      hypotheses.push('(b'+i+' → '+expr(t)+')');
      args.push('(iSub s (fun z => '+expr(t,'z')+') x)');
    }
    for(const j of deps){
      const r=get(j);
      hypotheses.push('('+guard(r.guard)+' → b'+r.target+')');
      args.push('(lemma'+j+' x)');
    }
    if(extra!==undefined){hypotheses.push(guard(extra));args.push('hx')}
    const pad=extra===undefined?'  ':'    ';
    lines.push(pad+'have step : ∀ ('+names.join(' ')+' : Prop), '+hypotheses.concat(expr(result)).join(' → ')+' := by',
      pad+'  intro '+names.join(' '),pad+'  intros',
      pad+'  first | grind (splits := 64) | (simp only [← Classical.or_iff_not_imp_left] at * <;> grind (splits := 64)) | (by_cases hv : v0 <;> simp_all)',
      pad+'exact step '+args.join(' '));
  }
  for(const r of proof.rules){
    const body=c.boxes[r.target];
    const opened=bits(r.guard).reduce((prev,i)=>
      '(s.inter _ _ '+prev+' (interior s (fun z => '+expr(c.boxes[i],'z')+')))','s.total');
    lines.push('  have lemma'+r.id+' : ∀ x, '+guard(r.guard,'x')+' → b'+r.target+' x := by',
      '    apply MDA.Modal.lift s (U := fun x => '+guard(r.guard,'x')+') (A := fun z => '+expr(body,'z')+') '+opened,
      '    intro x hx');
    local(r.deps,body,r.guard);
  }
  lines.push('  intro x');
  local(proof.final,c.goal);
  return lines;
}
function negative(c,w){
  const n=w.masks.length;
  const set=ids=>ids.length?'('+ids.map(i=>'x.val = '+i).join(' ∨ ')+')':'False';
  const rows=w.successors.map(row=>row.reduce((mask,j)=>mask|(1<<j),0));
  const lines=['def row (x : Fin '+n+') : Nat := '+
    rows.slice(0,-1).map((a,i)=>'if x.val = '+i+' then '+a+' else ').join('')+rows.at(-1),
    'def rel (x y : Fin '+n+') : Prop := (row x).testBit y.val = true',
    'set_option maxHeartbeats 2400000 in',
    'def frame : Frame (Fin '+n+') := ⟨rel, by unfold rel; decide, by unfold rel; decide⟩'];
  for(const [i] of c.vars.entries())
    lines.push('def v'+i+' (x : Fin '+n+') : Prop := '+set(w.valuations.flatMap((v,k)=>(v&(1<<i))?[k]:[])));
  return lines;
}
function refutation(c,w){
  const n=w.masks.length;
  const simplify='simp (config := {decide := true}) only ['+reduce+', Frame.evalOpen, Frame.evalI, frame, rel, '+
    c.vars.map((_,i)=>'v'+i).join(', ')+']';
  const lines=['  refine ⟨by decide, ?_⟩','  intro h','  have bad := (h (Fin '+n+') frame.space).2',
    '  unfold conclusion at bad'];
  for(const [i,v] of c.vars.entries()){
    if(v.domain==='S')lines.push('  specialize bad v'+i+' trivial');
    else{
      const body=v.domain==='O'?'v'+i:'(fun x => ¬ v'+i+' x)';
      lines.push('  have d'+i+' : frame.space.opens '+body+' := by',
        '    '+simplify+' <;> decide','  specialize bad v'+i+' d'+i);
    }
  }
  lines.push('  apply absurd bad','  '+simplify+' <;> decide');
  return lines;
}
function emit(source,index=0,options){
  if(!Number.isSafeInteger(index)||index<0)throw Error('Indice');
  const proof=solve(source,options);
  if(!['proof','model'].includes(proof.status))return null;
  const c=compile(source),w=proof.witness;
  if(w&&w.masks.length>8)return null;
  const script=['namespace Case'+index,'def conclusion : Formula := '+syntax(c.tree),
    ...(w?negative(c,w):[]),
    'set_option maxHeartbeats 2400000 in','set_option synthInstance.maxSize 4096 in',
    'theorem result'+index+' : conclusion.text = '+JSON.stringify(c.source)+' ∧',
    '    conclusion.ok (fun _ => none) = true ∧',
    (w?'    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by':
       '    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by'),
    '  refine ⟨rfl, ?_⟩',...(w?refutation(c,w):positive(c,proof)),
    '#print axioms result'+index,'end Case'+index].join('\n');
  return {source:script,right:c.source,universal:!w,...(w?{witness:w}:{}),
    proof:{method:'modal',...proof,boxes:c.boxes,variables:c.vars}};
}
module.exports={emit,header};

// Compose the generated forward law and a sufficient instance of the
// converse. The final statement contains the full universal test.
function termAt(t){
  if(t==='B')return 'w';
  if(t==='A')return 'v';
  if(Array.isArray(t)&&t.length===3&&['join','meet'].includes(t[0]))
    return '(fun z => '+termAt(t[1])+' z '+(t[0]==='meet'?'∧':'∨')+' '+termAt(t[2])+' z)';
  if(!Array.isArray(t)||t.length!==2)throw Error('Sostituzione non valida');
  const a=termAt(t[1]);
  if(t[0]==='neg')return '(fun z => ¬ '+a+' z)';
  if(t[0]==='cl')return '(K s '+a+')';
  if(t[0]==='int')return '(I s '+a+')';
  throw Error('Operatore di sostituzione non ammesso');
}
const clean=s=>engine.validate(engine.parse(s));
function joinLaw(tree,index,imports,steps,base='Support'){
  if(!Number.isSafeInteger(index)||index<0)throw Error('Indice');
  const right=engine.print(engine.validate(tree));
  const source=['namespace '+base+index,...imports,'end '+base+index,
    'namespace Case'+index,'def conclusion : Formula := '+syntax(tree),
    'set_option maxHeartbeats 2400000 in',
    'theorem result'+index+' : conclusion.text = '+JSON.stringify(right)+' ∧',
    '    conclusion.ok (fun _ => none) = true ∧',
    '    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by',
    '  refine ⟨rfl, by decide, ?_⟩','  intro X s','  refine ⟨by decide, ?_⟩',
    '  unfold conclusion',
    '  have firstLaw := ('+base+index+'.Case0.result0.2.2 s).2',
    '  have secondLaw := ('+base+index+'.Case1.result1.2.2 s).2',
    '  unfold '+base+index+'.Case0.conclusion at firstLaw',
    '  unfold '+base+index+'.Case1.conclusion at secondLaw',
    '  simp only ['+reduce.replace(', dualBox','')+', allowed, Value] at firstLaw secondLaw ⊢',
    ...steps,'#print axioms result'+index,'end Case'+index].join('\n');
  return {source,right,universal:true};
}
function characterize(plan,index=0){
  const forward=emit(plan.forward,0),reverse=emit(plan.converse,1);
  if(!forward?.universal||!reverse?.universal)return null;
  const args=plan.args.map(t=>termAt(t)+' trivial').join(' ');
  const calls=plan.args.map(t=>'(h '+termAt(t)+' trivial)');
  const use=calls.length===1?calls[0]:'⟨'+calls.join(', ')+'⟩';
  return {...joinLaw(clean(plan.claim),index,[forward.source,reverse.source],plan.projected?[
    '  intro v _','  constructor','  · intro h w hw; exact firstLaw v trivial w hw h',
    '  · intro h; exact secondLaw v trivial '+use]:[
    '  intro v _','  constructor','  · intro h; exact firstLaw v h',
    '  · intro h; exact secondLaw v trivial (h '+args+')']),
    proof:{method:'characterization',args:plan.args,dependencies:[forward.right,reverse.right]}};
}
function bridge([p,q],index=0){
  const f=characterize(p,0),g=characterize(q,1);
  if(!f||!g)return null;
  const x=clean(f.right),y=clean(g.right);
  if(engine.print(x[3][1])!==engine.print(y[3][1]))return null;
  const tree=['all','A','S',['iff',x[3][2],y[3][2]]];
  return {...joinLaw(tree,index,[f.source,g.source],[
    '  intro v _','  exact (firstLaw v trivial).symm.trans (secondLaw v trivial)'],'Bridge'),
    proof:{method:'bridge',dependencies:[f.right,g.right]}};
}
module.exports.characterize=characterize;
module.exports.bridge=bridge;

// A corollary must use the proofs along its path, even if a direct search
// might also have succeeded. Each generated source includes its dependencies.
function pathProof(steps,index=0){
  if(!Number.isSafeInteger(index)||index<0||!Array.isArray(steps)||steps.length<2||steps.length>12)
    throw Error('Cammino non valido');
  const imports=[],names=[],trees=steps.map(s=>clean(s));
  for(const [k,t] of trees.entries()){
    if(t[0]!=='all'||t[1]!=='A'||t[2]!=='S'||t[3][0]!=='imp')throw Error('Forma del lemma non valida');
    if(k&&engine.print(trees[k-1][3][2])!==engine.print(t[3][1]))throw Error('Estremi incompatibili');
    const fact=emit(steps[k],k);
    if(!fact?.universal)return null;
    imports.push(fact.source);
    names.push('Path'+index+'.Case'+k+'.result'+k);
  }
  const tree=['all','A','S',['imp',trees[0][3][1],trees.at(-1)[3][2]]];
  const right=engine.print(engine.validate(tree));
  const proof=names.reduce((h,n)=>'(('+n+'.2.2 s).2 v trivial '+h+')','hp');
  const source=['namespace Path'+index,...imports,'end Path'+index,
    'namespace Case'+index,'def conclusion : Formula := '+syntax(tree),
    'set_option maxHeartbeats 2400000 in',
    'theorem result'+index+' : conclusion.text = '+JSON.stringify(right)+' ∧',
    '    conclusion.ok (fun _ => none) = true ∧',
    '    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by',
    '  refine ⟨rfl, by decide, ?_⟩','  intro X s','  refine ⟨by decide, ?_⟩',
    '  intro v _ hp','  exact '+proof,
    '#print axioms result'+index,'end Case'+index].join('\n');
  return {source,right,universal:true,proof:{method:'transitivity',dependencies:steps}};
}
module.exports.pathProof=pathProof;

// Compose a sufficiency proof with separately synthesized necessities.
function synthesis(plan,index=0){
  if(!Number.isSafeInteger(index)||index<0||!plan.needs.length||plan.needs.length>3)throw Error('Piano non valido');
  const facts=[plan.forward,...plan.needs.map(n=>n.formula)].map((t,i)=>emit(t,i));
  if(facts.some(q=>!q?.universal))return null;
  const tree=clean(plan.claim),right=engine.print(tree),ns='Learn'+index;
  const tuple=xs=>xs.length===1?xs[0]:'⟨'+xs.join(', ')+'⟩';
  const lines=['namespace '+ns,...facts.map(f=>f.source),'end '+ns,
    'namespace Case'+index,'def conclusion : Formula := '+syntax(tree),
    'set_option maxHeartbeats 3200000 in',
    'theorem result'+index+' : conclusion.text = '+JSON.stringify(right)+' ∧',
    '    conclusion.ok (fun _ => none) = true ∧',
    '    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by',
    '  refine ⟨rfl, by decide, ?_⟩','  intro X s','  refine ⟨by decide, ?_⟩','  unfold conclusion'];
  facts.forEach((f,i)=>{
    const prefix=ns+'.Case'+i+'.';
    lines.push('  have law'+i+' := ('+prefix+'result'+i+'.2.2 s).2','  unfold '+prefix+'conclusion at law'+i);
  });
  const calls=plan.needs.map(({args},i)=>'(law'+(i+1)+' v trivial '+tuple(args.map(t=>'(h '+termAt(t)+' trivial)'))+')');
  lines.push('  simp only ['+reduce.replace(', dualBox','')+', allowed, Value] at '+facts.map((_,i)=>'law'+i).join(' ')+' ⊢',
    '  intro v _','  constructor','  · intro h w hw; exact law0 v trivial w hw h',
    '  · intro h; exact '+tuple(calls),'#print axioms result'+index,'end Case'+index);
  return {right,source:lines.join('\n'),universal:true,
    proof:{method:'synthesis',dependencies:facts.map(f=>f.right),needs:plan.needs}};
}
function obstruction({p,large,small,t},index=0){
  if(!Number.isSafeInteger(index)||index<0||!p.every(i=>Number.isSafeInteger(i)&&i>=0&&i<small.successors.length))throw Error('Proiezione non valida');
  const tree=clean(engine.print(['all','A','S',['all','B','S',t]])),right=engine.print(tree);
  const n=p.length,m=small.successors.length;
  if(n!==large.successors.length||n>8||m>3||m<1||m>=n)throw Error('Dimensione non valida');
  const defs=(name,w,count)=>['namespace '+name,...negative({vars:Array(count).fill(0)},{...w,masks:w.successors}),'end '+name];
  const ids=p.slice(0,m).map((_,i)=>i);
  const lines=['namespace Case'+index,'open MDA.Projection','def conclusion : Formula := '+syntax(tree),
    'def body : Formula := '+syntax(tree[3]),...defs('Big',large,2),...defs('Tiny',small,1),
    'def project (x : Fin '+n+') : Fin '+m+' := '+p.slice(0,-1).map((v,i)=>'if x.val = '+i+' then '+v+' else ').join('')+p.at(-1),
    'set_option maxHeartbeats 4000000 in',
    'theorem result'+index+' : conclusion.text = '+JSON.stringify(right)+' ∧',
    '    conclusion.ok (fun _ => none) = true ∧ conclusion = .univ "A" .S body ∧ ¬ expressible body := by',
    '  refine ⟨rfl, by decide, rfl, ?_⟩',
    '  apply obstruction Big.frame Tiny.frame project Big.v0 Tiny.v0',
    '  · constructor <;> try simp only [Big.frame, Tiny.frame, Big.rel, Tiny.rel]' ,'    all_goals (try simp only [← Classical.not_forall_not]) <;> decide',
    '  · unfold Big.v0 Tiny.v0; decide',
    '  · intro h','    unfold query body at h','    specialize h Big.v1 trivial','    apply absurd h',
    '    simp (config := {decide := true}) only ['+reduce+', Frame.evalI, Big.frame, Big.rel, Big.v0, Big.v1] <;> decide',
    '  · unfold query body','    intro B _','    change Fin '+m+' → Prop at B',
    '    have casesB : ∀ i : Fin '+m+', '+ids.map(i=>'i = '+i).join(' ∨ ')+' := by decide',
    '    have eqB : B = (fun i => '+ids.map(i=>'(i = '+i+' ∧ B '+i+')').join(' ∨ ')+') := by',
    '      funext i','      apply propext','      rcases casesB i with '+ids.map(()=>'rfl').join(' | ')+' <;> simp (config := {decide := true})',
    '    simp (config := {decide := true}) only ['+reduce+', Frame.evalI, Tiny.frame, Tiny.rel, Tiny.v0]',
    '    rw [eqB]',
    '    '+ids.map(i=>'by_cases h'+i+' : B '+i).join(' <;> ')+' <;> simp (config := {decide := true}) only ['+ids.map(i=>'h'+i).join(', ')+'] <;> decide',
    '#print axioms result'+index,'end Case'+index];
  return {right,source:lines.join('\n'),proof:{method:'obstruction',p,large,small}};
}
module.exports.synthesis=synthesis;
module.exports.obstruction=obstruction;

// On an isolated failed goal, split local truth values in reverse order.
// The hypothesis list and the theorem statement are unchanged.
function retrySynthesis(plan,index=0){
  return splitProof(synthesis(plan,index));
}
function splitProof(q){
  if(!q)return null;
  let names=[];
  q.source=q.source.split('\n').map(line=>{
    if(/^ +intro v0( [vb]\d+)*$/.test(line))names=line.trim().slice(6).split(' ');
    if(!line.includes('by_cases hv : v0')||names.length>8)return line;
    const steps=names.slice().reverse().map(x=>'by_cases split_'+x+' : '+x+' <;> simp_all');
    return line.replace('by_cases hv : v0 <;> simp_all',steps.join(' <;> '));
  }).join('\n');
  q.proof.retry='cases';
  return q;
}
module.exports.retrySynthesis=retrySynthesis;

// A typed composition layer. All imported facts are regenerated from MDA/1.
function assemble(tree,deps,steps,index,method){
  if(!Number.isSafeInteger(index)||index<0)throw Error('Indice');
  const facts=deps.map((f,i)=>emit(f,i));
  if(facts.some(f=>!f?.universal))return null;
  const right=engine.print(engine.validate(tree)),ns='Derived'+index;
  const lines=['namespace '+ns,...facts.map(f=>f.source),'end '+ns,
    'namespace Case'+index,'def conclusion : Formula := '+syntax(tree),
    'set_option maxHeartbeats 4200000 in',
    'theorem result'+index+' : conclusion.text = '+JSON.stringify(right)+' ∧',
    '    conclusion.ok (fun _ => none) = true ∧',
    '    ∀ {X : Type u} (s : MDA.Space X), satisfies s conclusion := by',
    '  refine ⟨rfl, by decide, ?_⟩','  intro X s','  refine ⟨by decide, ?_⟩','  unfold conclusion'];
  facts.forEach((f,i)=>{
    const prefix=ns+'.Case'+i+'.';
    lines.push('  have aux'+i+' := ('+prefix+'result'+i+'.2.2 s).2','  unfold '+prefix+'conclusion at aux'+i);
  });
  lines.push('  simp only ['+reduce.replace(', dualBox','')+', allowed, Value] at '+facts.map((_,i)=>'aux'+i).join(' ')+' ⊢',
    ...steps,'#print axioms result'+index,'end Case'+index);
  return {right,source:lines.join('\n'),universal:true,proof:{method,dependencies:deps}};
}
function extension(plan,index=0){
  const {h,d,claim,restrict,recover}=plan;
  if(!['O','C'].includes(d))throw Error('Dominio');
  const test=d==='O'?'(I s w) (interior s w)':'(K s w) (closure s w)';
  const use=h?'⟨h.1, h.2 '+test+'⟩':'(h '+test+')';
  return assemble(clean(claim),[restrict,recover,...(h?[h.reason]:[])],
    ['  intro v _','  constructor','  · intro h',
     ...(h?['    refine ⟨aux2 v trivial (h '+termAt(h.arg)+' trivial), ?_⟩']:[]),
     '    intro w hw','    exact aux0 v trivial w hw (h w trivial)',
     '  · intro h w _','    exact aux1 v trivial w trivial '+use],index,'extension');
}
module.exports.extension=extension;
function transport(plan,index=0){
  const deps=[],steps=plan.back?['  constructor']:[];
  function tuple(xs){
    return xs.length===1?xs[0]:'⟨'+xs.join(', ')+'⟩';
  }
  for(const [part,target] of [[plan.forward,plan.right],[plan.back,plan.left]]){
    if(!part)continue;
    const pre=target.ps.length?' ht':'';
    const calls=part.needs.map(f=>'(aux'+(deps.push(f)-1)+' v trivial w trivial'+pre+')');
    const use=calls.length?'(inst '+tuple(calls)+')':'inst';
    const maps=part.terms.map(t=>'(fun v w : X → Prop => '+termAt(t)+')').join(' ');
    const last=deps.push(part.finish)-1;
    steps.push('  · intro h','    refine MDA.Reindex.pair '+maps+' h ?_', '    intro v w inst'+pre,
      '    exact aux'+last+' v trivial w trivial '+(pre?tuple([...target.ps.map((_,i)=>target.ps.length===1?'ht':'ht'+'.2'.repeat(i)+(i===target.ps.length-1?'':'.1')),use]):use));
  }
  return splitProof(assemble(clean(plan.claim),deps,steps,index,'transport'));
}
module.exports.transport=transport;
function finiteArrow(plan,index=0){
  const tree=clean(plan.claim),right=engine.print(tree);
  const {n,opens}=plan;
  if(!Number.isInteger(index)||index<0||tree[0]!=='imp'||!Number.isInteger(n)||n<0||n>4||
    !Array.isArray(opens)||opens.length>16||opens.some(x=>!Number.isInteger(x)||x<0||x>=2**n))throw Error('Modello');
  const source=['namespace Case'+index,
    'def conclusion : Formula := '+syntax(tree),
    'def model : MDA.Core.Space := ⟨'+n+', ['+opens.join(', ')+']⟩',
    'def l : Formula := '+syntax(tree[1]),'def r : Formula := '+syntax(tree[2]),
    'set_option maxHeartbeats 5000000','set_option maxRecDepth 8192',
    'theorem result'+index+' : conclusion.text = '+JSON.stringify(right)+' ∧',
    '    conclusion.ok (fun _ => none) = true ∧',
    '    ¬ (∀ (X : Type) (s : MDA.Space X), satisfies s conclusion) := by',
    '  refine ⟨rfl, by decide, ?_⟩',
    '  have cert : Refuted model l r '+JSON.stringify(engine.print(tree[1]))+' '+JSON.stringify(engine.print(tree[2]))+' :=',
    '    refute model l r _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)',
    '  obtain ⟨s,_,_,hl,hr⟩ := MDA.Transfer.countermodel cert',
    '  intro h','  exact hr ⟨by decide, (h _ s).2 hl.2⟩',
    '#print axioms result'+index,'end Case'+index].join('\n');
  return {right,source,universal:false,witness:{n,opens},proof:{method:'transfer-refutation'}};
}
module.exports.finiteArrow=finiteArrow;
