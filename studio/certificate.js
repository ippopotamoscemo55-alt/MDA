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
  if(decision){modules.unshift('Core');modules.push(decision==='sample'?'Sample':'Decision')}
  return modules.map(name=>{
   const text=typeof FORMAL!=='undefined'?FORMAL[name]:
    require('node:fs').readFileSync(require('node:path').join(__dirname,'lean/'+name+'.lean'),'utf8');
   return text.replace(/^import [A-Za-z]+$/gm,'')
  });
 }
 function sample({left,right,size}){
  const cfg=engine.compile({source:left,goal:right,size,depth:0,max:1});
  if(cfg.modelSize!==size||engine.print(cfg.root)!==left||engine.print(cfg.goal)!==right)
   throw Error('Formule o limite del campione incoerenti.');
  const pool=engine.models.filter(m=>m.X.length<=size);
  if(!pool.length)throw Error('Campione vuoto.');
  const models=pool.map(m=>'⟨'+m.X.length+', ['+m.O.join(', ')+']⟩');
  return [...dependencies('sample'),'namespace MDASample','open MDA.Core',
   'set_option maxHeartbeats 4000000','set_option maxRecDepth 8192',
   'def premise : Formula := '+syntax(cfg.root),
   'def conclusion : Formula := '+syntax(cfg.goal),
   'example : premise.text = '+JSON.stringify(left)+' := rfl',
   'example : conclusion.text = '+JSON.stringify(right)+' := rfl',
   'def pool : List Space := ['+models.join(',\n  ')+']',
   'theorem result : MDA.Sample.OnList premise conclusion pool :=',
   '  MDA.Sample.correct premise conclusion pool (by decide) (by decide) (by decide)',
   '#print axioms result','end MDASample',''].join('\n')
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
 // Reconstruct from the concrete formulas. Neither stored effects nor search verdicts
 // are trusted. Every returned name belongs to the fixed MoveProof vocabulary.
 function step(a,b){
  const same=(x,y)=>engine.print(x)===engine.print(y);
  if(!Array.isArray(a)||!Array.isArray(b)){
   if(Array.isArray(b)&&b[0]==='cl'&&same(a,b[1]))return 'enlarge';
   if(Array.isArray(a)&&a[0]==='int'&&same(a[1],b))return 'shrink';
   return null
  }
  const op=a[0],to=b[0],tail=(a,b)=>a.length===b.length&&a.slice(1).every((v,i)=>same(v,b[i+1]));
  if(op==='and'&&same(a[1],b))return 'leftPart';
  if(op==='and'&&same(a[2],b))return 'rightPart';
  if(to==='or'&&same(a,b[1]))return 'leftChoice';
  if(to==='or'&&same(a,b[2]))return 'rightChoice';
  if(op==='not'&&a[1][0]==='not'&&same(a[1][1],b))return 'doubleElim';
  if(to==='not'&&b[1][0]==='not'&&same(a,b[1][1]))return 'doubleIntro';
  if(to==='cl'&&same(a,b[1]))return 'enlarge';
  if(op==='int'&&same(a[1],b))return 'shrink';
  if(tail(a,b)){
   const rule={'and/or':'andOr','iff/imp':'iffImp','same/sub':'sameSub','int/cl':'innerOuter','meet/join':'meetJoin'}[op+'/'+to];
   if(rule)return rule;
   if(op==='all'&&to==='ex'&&a[2]!=='X')return '(nonpoint (by decide))'
  }
  if(op==='ex'&&to==='all'&&a[3][0]==='all'&&a[1]!==a[3][1]&&
     same(b,[...a[3].slice(0,3),['ex',a[1],a[2],a[3][3]]]))return '(uniform (by decide))';
  if(op!==to)return null;
  if((op==='all'||op==='ex')&&a[1]===b[1]&&same(a[3],b[3])){
   return {'allSO':'allOpen','allSC':'allClosed','exOS':'exOpen','exCS':'exClosed'}[op+a[2]+b[2]]||null
  }
  const diff=a.map((v,i)=>same(v,b[i])?0:i).filter(Boolean);
  if(diff.length!==1)return null;
  const i=diff[0],rule={
   all3:'underAll',ex3:'underEx',not1:'-negative',and1:'andL',and2:'andR',or1:'orL',or2:'orR',
   imp1:'-impL',imp2:'impR',in2:'member',sub1:'-subL',sub2:'subR',disj1:'-disjL',disj2:'-disjR',
   cl1:'closure',int1:'interior',neg1:'-complement',meet1:'meetL',meet2:'meetR',join1:'joinL',join2:'joinR'
  }[op+i];
  if(!rule)return null;
  const reverse=rule.startsWith('-'),proof=reverse?step(b[i],a[i]):step(a[i],b[i]);
  return proof?'('+rule.replace(/^-/,'')+' '+proof+')':null
 }
 const research=typeof module!=='undefined'&&module.exports?require('./research'):MDAResearch;
 const {alphaKey}=research(engine,checker);
 function directed(a,b){
  const local=step(a,b);
  if(local)return local;
  if(a[0]===b[0]&&alphaKey(a)===alphaKey(b))return '(by intro X s e h; exact h)';
  return null
 }
 // No finite truth vector or user-provided direction can license an implication.
 function routes(rows,edges=[]){
  const trees=rows.map(r=>engine.validate(engine.parse(r.formula)));
  const out=trees.map(()=>[]),incoming=trees.map(()=>[]),seen=new Set();
  function link(i,j){
   if(i===j||!Number.isInteger(i)||!Number.isInteger(j)||!trees[i]||!trees[j])return;
   const key=i+':'+j;if(seen.has(key))return;seen.add(key);
   if(directed(trees[i],trees[j])){out[i].push(j);incoming[j].push(i)}
  }
  function pair(i,j){link(i,j);link(j,i)}
  for(let i=1;i<rows.length;i++){pair(0,i);pair(rows[i].parent,i)}
  for(const [i,j] of edges)pair(i,j);
  function bfs(adj){
   const paths=new Map([[0,[0]]]),q=[0];
   for(let pos=0;pos<q.length;pos++){
    const i=q[pos],path=paths.get(i);if(path.length>=11)continue;
    for(const j of adj[i])if(!paths.has(j)){paths.set(j,path.concat(j));q.push(j)}
   }
   return paths
  }
  const forward=bfs(out),back=bfs(incoming);
  return rows.map((r,i)=>i===0?{}:{
   forward:forward.get(i),back:back.get(i)?.slice().reverse()
  })
 }
 function pathProof(sources){
  if(!Array.isArray(sources)||sources.length<2||sources.length>11)return null;
  const trees=sources.map(s=>engine.validate(engine.parse(s)));
  const steps=trees.slice(1).map((b,i)=>directed(trees[i],b));
  if(!steps.every(Boolean))return null;
  const names=trees.map((_,i)=>'node'+i);
  const defs=trees.flatMap((t,i)=>[
   'def '+names[i]+' : Formula := '+syntax(t),
   'example : '+names[i]+'.text = '+JSON.stringify(engine.print(t))+' := rfl',
   'example : '+names[i]+'.ok (fun _ => none) = true := by decide'
  ]);
  const links=steps.map((proof,i)=>'theorem link'+i+' : Entails.{u} '+names[i]+' '+names[i+1]+' := '+proof);
  const proof=steps.slice(1).reduce((p,_,i)=>'(chain node'+(i+1)+' '+p+' link'+(i+1)+')','link0');
  const equivalent=trees.length===2&&alphaKey(trees[0])===alphaKey(trees[1]);
  const claim=equivalent?[
   'theorem result {X : Type u} (s : MDA.Space X) : satisfies s node0 ↔ satisfies s node1 := by',
   '  rw [satisfies, satisfies, and_iff_right (by decide), and_iff_right (by decide)]',
   '  exact Iff.rfl'
  ]:[
   'theorem result {X : Type u} (s : MDA.Space X) : satisfies s node0 → satisfies s '+names.at(-1)+' :=',
   '  MDA.MoveProof.closed s '+proof+' (by decide)'
  ];
  const body=['namespace MDAPath','set_option maxRecDepth 8192','open MDA.Core MDA.General MDA.MoveProof','universe u',...defs,...links,
   ...claim,'#print axioms result','end MDAPath',''].join('\n');
  return {steps,body,equivalent,source:()=>withMoves(body)}
 }
 function withMoves(body){
   const modules=['Core','Separation','Cofinite','General','MoveProof'];
   return modules.map(name=>{
    const text=typeof FORMAL!=='undefined'?FORMAL[name]:
     require('node:fs').readFileSync(require('node:path').join(__dirname,'lean/'+name+'.lean'),'utf8');
    return text.replace(/^import [A-Za-z]+$/gm,'')
   }).concat(body).join('\n')
 }
 // Compile the actual paths on demand. Only canonical text identifies a node.
 // A finite profile, even a complete one, never authorizes an edge.
 function batch(paths){
  const nodes=new Map(),edges=new Map(),targets=new Map(),lines=[];
  function intern(source){
   const t=engine.validate(engine.parse(source)),key=engine.print(t);
   if(!nodes.has(key)){
    const id=nodes.size;
    nodes.set(key,{t,id});
    lines.push('def f'+id+' : Formula := '+syntax(t),
     'example : f'+id+'.text = '+JSON.stringify(key)+' := rfl',
     'example : f'+id+'.ok (fun _ => none) = true := by decide')
   }
   return nodes.get(key)
  }
  if(!Array.isArray(paths)||!paths.length)return null;
  for(const path of paths){
   if(!Array.isArray(path)||path.length<2||path.length>11)return null;
   const seq=path.map(intern),start=seq[0].id,end=seq.at(-1).id;
   let proof;
   for(let i=1;i<seq.length;i++){
    const a=seq[i-1],b=seq[i],key=a.id+'_'+b.id;
    if(!edges.has(key)){
     const stepProof=directed(a.t,b.t);
     if(!stepProof)return null;
     edges.set(key,'edge'+key);
     lines.push('theorem edge'+key+' : Entails.{u} f'+a.id+' f'+b.id+' := '+stepProof)
    }
    proof=i===1?edges.get(key):'(chain f'+a.id+' '+proof+' '+edges.get(key)+')'
   }
   if(start!==end)targets.set(start+'_'+end,{start,end,proof})
  }
  if(!targets.size)return null;
  for(const [key,{start,end,proof}] of targets){
   lines.push('theorem result'+key+' {X : Type u} (s : MDA.Space X) : satisfies s f'+start+' → satisfies s f'+end+' :=',
    '  MDA.MoveProof.closed s '+proof+' (by decide)','#print axioms result'+key);
  }
  for(const [key,{start,end}] of targets){
   if(start<end&&targets.has(end+'_'+start)){
    lines.push('theorem equivalent'+key+' {X : Type u} (s : MDA.Space X) : satisfies s f'+start+' ↔ satisfies s f'+end+' :=',
     '  ⟨result'+key+' s, result'+end+'_'+start+' s⟩','#print axioms equivalent'+key)
   }
  }
  const body=['namespace MDABatch','set_option maxRecDepth 8192','open MDA.Core MDA.General MDA.MoveProof',
   'universe u',...lines,'end MDABatch',''].join('\n');
  return {body,nodes:nodes.size,edges:edges.size,targets:targets.size,source:()=>withMoves(body)}
 }
 return {batch,certificate,transfer,sample,decision,pathProof,routes,alphaKey,syntax,environment,translate:source=>term(engine.validate(engine.parse(source)))}
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDALean;
