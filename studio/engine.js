"use strict";
// MDA/1. Immutable syntax trees. No eval, dynamic imports or executable user text.
function MDA(spaces){
const operators={'@member':'sf','@union':'f',and:'bb',or:'bb',imp:'bb',iff:'bb',not:'b',in:'ps',eq:'pp',sub:'ss',disj:'ss',same:'ss',open:'s',closed:'s',cl:'s',int:'s',neg:'s',meet:'ss',join:'ss',sing:'p'};
const ret={'@union':'s',cl:'s',int:'s',neg:'s',meet:'s',join:'s',sing:'s'};
const fail=m=>{throw new Error(m)};
const print=t=>Array.isArray(t)?'('+t.map(print).join(' ')+')':t;
// Derived notation expands before type checking. No new binders.
const notation=new Map([
 ['@ext',[1,a=>['int',['neg',a]]]],
 ['@boundary',[1,a=>['meet',['cl',a],['cl',['neg',a]]]]],
 ['@clopen',[1,a=>['and',['open',a],['closed',a]]]],
 ['@isolated',[1,x=>['open',['sing',x]]]],
 ['@adherent',[2,(x,a)=>['in',x,['cl',a]]]],
 ['@nbd',[2,(x,a)=>['in',x,['int',a]]]],
 ['@limit',[2,(x,a)=>['in',x,['cl',['meet',a,['neg',['sing',x]]]]]]]
]);
function parse(s){
 if(typeof s!=='string'||s.length>2400)fail('Inserisci una formula di massimo 2400 caratteri.');
 const ts=s.match(/[^\s()]+|[()]/g)||[];let at=0;
 function term(depth){
  if(depth>32)fail('Annidamento oltre 32 livelli.');
  const tok=ts[at++];
  if(!tok||tok===')')fail('Manca un termine. Controlla le parentesi.');
  if(tok==='('){
   const parts=[];
   while(at<ts.length&&ts[at]!==')')parts.push(term(depth+1));
   if(ts[at++]!==')'||!parts.length)fail('Parentesi mancante o vuota.');
   if(typeof parts[0]!=='string')fail('Il primo elemento deve essere un operatore.');
   if(notation.has(parts[0])){
    const [arity,expand]=notation.get(parts[0]);
    if(parts.length!==arity+1)fail('Numero di argomenti errato per '+parts[0]);
    const tree=expand(...parts.slice(1));
    if(print(tree).length>2400)fail('Espansione oltre 2400 caratteri.');
    return tree;
   }
   return parts;
  }
  if(tok==='@member'||tok==='@union'||notation.has(tok))return tok;
  if(!/^\$?[a-zA-Z][a-zA-Z0-9_]{0,30}$/.test(tok))fail('Simbolo non valido: '+tok);
  return tok;
 }
 let t=term(0);if(at!==ts.length)fail('Testo dopo la formula.');return t;
}
const quant=t=>Array.isArray(t)&&['all','ex'].includes(t[0]);
// Named generators are typed holes with an implicit identity production.
// Their alternatives can refer to each other; only one production fires per edge.
function grammar(text){
 const gens=new Map();
 if(typeof text!=='string'||text.length>3600)fail('Grammatica oltre 3600 caratteri.');
 for(const raw of text.split('\n')){
  const line=raw.trim(); if(!line||line.startsWith('#'))continue;
  const m=line.match(/^gen\s+([A-Za-z][A-Za-z0-9_]{0,28})\s+([SB])\s*=\s*(.+)$/);
  if(!m)fail('Produzione attesa: gen Orbita S = (cl (Orbita $a)) | (neg (Orbita $a))');
  const [,name,sort,body]=m;
  if(gens.has(name)||Object.hasOwn(operators,name)||['all','ex'].includes(name))fail('Nome duplicato o riservato: '+name);
  const options=body.split('|').map(s=>parse(s.trim()));
  if(options.length>8||gens.size>=10)fail('Massimo 10 generatori e 8 alternative per ciascuno.');
  gens.set(name,{sort:sort.toLowerCase(),options});
 }
 for(const [name,g] of gens){
  function type(t){
   if(t==='$a')return g.sort;
   if(!Array.isArray(t))fail('È ammesso il solo parametro $a.');
   const op=t[0],args=t.slice(1).map(type).join('');
   if(gens.has(op)&&args===gens.get(op).sort)return args;
   if(Object.hasOwn(operators,op)&&args===operators[op])return ret[op]||'b';
   fail('Produzione non valida in '+name+': '+op);
  }
  for(const t of g.options){
   if(type(t)!==g.sort)fail('Risultato del tipo sbagliato in '+name);
   if([t].flat(Infinity).filter(x=>x==='$a').length>4)fail('Ripeti $a al massimo quattro volte.');
  }
 }
 return gens;
}
function concrete(t,gens){
 if(!Array.isArray(t))return t;
 if(gens.has(t[0]))return concrete(t[1],gens);
 if(quant(t))return [...t.slice(0,3),concrete(t[3],gens)];
 return [t[0],...t.slice(1).map(v=>concrete(v,gens))];
}
function validate(t,gens=new Map()){
 let n=0,q=0;
 function visit(a,ctx,d){
  if(++n>180||d>32)fail('Formula troppo grande.');
  if(typeof a==='string'){
   if(!ctx.has(a))fail('Variabile libera: '+a);
   return ctx.get(a);
  }
  let [op,x,k,b]=a;
  if(quant(a)){
   if(++q>10||a.length!==4||typeof x!=='string'||!(/^[a-zA-Z]/.test(x))||ctx.has(x)||!['X','O','C','S','F'].includes(k))
    fail('Quantificatore non valido. Usa (all x X formula) con variabile nuova. Massimo 10 quantificatori.');
   if(visit(b,new Map(ctx).set(x,k==='X'?'p':k==='F'?'f':'s'),d+1)!=='b')fail('Serve una proposizione dopo il quantificatore.');
   return 'b';
  }
  if(gens.has(op)){
   const typ=gens.get(op).sort;
   if(a.length!==2||visit(x,ctx,d+1)!==typ)fail('Tipo non valido per '+op);
   return typ;
  }
  if(!Object.hasOwn(operators,op))fail('Operatore sconosciuto: '+op);
  let args=a.slice(1).map(z=>visit(z,ctx,d+1)).join('');
  if(args!==operators[op])fail('Argomenti errati per '+op+' (attesi '+operators[op]+': p punto, s insieme, f famiglia, b proposizione).');
  return ret[op]||'b';
 }
 if(visit(t,new Map(),0)!=='b')fail('La radice deve essere una proposizione.');
 return t;
}
function rules(src){
 if(typeof src!=='string'||src.length>4000)fail('Grammatica troppo lunga.');
 let defs=[];
 for(const raw of src.split('\n')){
  const s=raw.trim(); if(!s||s.startsWith('#'))continue;
  const m=s.match(/^([a-zA-Z][\w-]{0,35})\s*:\s*(.+?)\s*=>\s*(.+)$/);
  if(!m)fail('Regola attesa: nome: modello => sostituzione');
  const from=parse(m[2]),to=parse(m[3]);
  if(!Array.isArray(from)||defs.some(r=>r.name===m[1]))fail('Modello o nome di regola non valido.');
  const vars=new Set(from.flat(Infinity).filter(x=>x.startsWith('$')));
  for(const x of [to].flat(Infinity))if(x.startsWith('$')&&!vars.has(x))fail('Segnaposto non legato: '+x);
  // Binding edits are restricted to built-ins: never insert a binder via a template.
  for(const t of [from,to]){
   function check(a){
    if(typeof a==='string'){if(!a.startsWith('$'))fail('Usa segnaposti $a nei modelli.');return}
    if(!Object.hasOwn(operators,a[0])||operators[a[0]].length!==a.length-1)fail('Operatore o arità non ammessi: '+a[0]);
    a.slice(1).forEach(check);
   }
   check(t);
  }
  defs.push({name:m[1],from,to});
 }
 if(defs.length>12)fail('Massimo 12 regole per esecuzione.');
 return defs;
}
function match(p,t,e){
 if(typeof p==='string'){
  if(!p.startsWith('$'))return p===t;
  if(e.has(p))return print(e.get(p))===print(t);
  e.set(p,t);return true;
 }
 return Array.isArray(t)&&p.length===t.length&&p.every((a,i)=>match(a,t[i],e));
}
function fill(t,e){return Array.isArray(t)?t.map(x=>fill(x,e)):e.get(t)||t}
// MDA-Move/1. Positive sign means weakening for propositions, enlargement for sets.
const variance={
 all:[0,0,1],ex:[0,0,1],not:[-1],imp:[-1,1],and:[1,1],or:[1,1],
 in:[0,1],sub:[-1,1],disj:[-1,-1],neg:[-1],cl:[1],int:[1],meet:[1,1],join:[1,1]
};
const commutative=new Set(['and','or','iff','meet','join','eq','same','disj']);
function key(t,scope=[]){
 if(typeof t==='string')return '@'+scope.lastIndexOf(t);
 if(quant(t))return t[0]+':'+t[2]+'('+key(t[3],scope.concat(t[1]))+')';
 const [op,x]=t;
 if(['not','neg'].includes(op)&&Array.isArray(x)&&x[0]===op)return key(x[1],scope);
 const args=t.slice(1).map(a=>key(a,scope));
 if(commutative.has(op))args.sort();
 return op+'('+args.join(',')+')';
}
function describe(root,path,next){
 let t=root,sign=1;
 for(const i of path.split('.').slice(1)){
  sign*=variance[t[0]]?.[Number(i)-1]??0;
  t=t[i];
 }
 const before=print(t),after=print(next);
 const op=Array.isArray(t)?t[0]:'var',to=Array.isArray(next)?next[0]:'var';
 const same=(a,b)=>print(a)===print(b);
 let local=0,reason='Nessuna implicazione dedotta da questa regola.',kind='rewrite';
 if(quant(t)&&quant(next)){
  kind='quantifier';
  if(t[1]===next[1]&&same(t[3],next[3])){
   if(op===to&&t[2]!==next[2]&&[t[2],next[2]].includes('S')){
    local=(op==='all'?1:-1)*(t[2]==='S'?1:-1);
    reason='Aperti e chiusi sono sottoinsiemi. La restrizione agisce in versi opposti su ∀ ed ∃.';
   }else if(op!==to&&t[2]===next[2]){
    if(t[2]==='X')reason='X può essere vuoto. Il passaggio da ∀ a ∃ richiederebbe un punto.';
    else{local=op==='all'?1:-1;reason='Il dominio contiene almeno l’insieme vuoto.'}
   }
  }else if(quant(t[3])&&op!==t[3][0]&&same(next,[...t[3].slice(0,3),[op,t[1],t[2],t[3][3]]])){
   local=op==='all'?-1:1;reason='Un testimone uniforme funziona anche come testimone dipendente.';
  }
 }else if(Array.isArray(next)&&next.length===2&&same(next[1],t)){
  kind='wrap';
  if(to==='cl'){local=1;reason='La chiusura contiene l’insieme originale.'}
  if(to==='int'){local=-1;reason='L’interno è contenuto nell’insieme originale.'}
 }else if(Array.isArray(t)&&t.length===2&&same(t[1],next)){
  kind='unwrap';
  if(op==='cl'||op==='int'){local=op==='cl'?-1:1;reason='Si elimina un operatore estensivo o contrattivo.'}
 }else if(Array.isArray(t)&&Array.isArray(next)&&same(t.slice(1),next.slice(1))){
  kind='operator';
  const pairs=[['and','or'],['same','sub'],['meet','join'],['int','cl'],['iff','imp']];
  for(const [a,b] of pairs)if((op===a&&to===b)||(op===b&&to===a)){
   local=op===a?1:-1;reason='A parità di argomenti, '+a+' implica '+b+' o vi è contenuto.';
  }
 }
 const direction=sign*local;
 if(!sign)reason='Il contesto non garantisce monotonia.';
 else if(sign<0&&local)reason+=' Il contesto inverte il verso.';
 return {id:'MDA-Move/1:'+kind+':'+op+'>'+to,kind,path,before,after,reason,
  polarity:sign>0?'positive':sign<0?'negative':'mixed',
  effect:direction>0?'weaken':direction<0?'strengthen':'unknown'};
}
function* localMoves(t,cfg){
 if(quant(t)){
  const [op,v,k,b]=t;
  if(cfg.swap&&quant(b)&&b[0]!==op)yield [[b[0],b[1],b[2],[op,v,k,b[3]]],'Scambia '+v+' / '+b[1]];
  if(cfg.flip)yield [[op==='ex'?'all':'ex',v,k,b],'Inverti '+op+' '+v];
  if(cfg.domains&&['O','C','S'].includes(k))for(let kind of ['O','C','S'])if(k!==kind)yield [[op,v,kind,b],k+' → '+kind+' per '+v];
 }else if(cfg.structural){
  if(Array.isArray(t)){
   for(const group of [['and','or','imp','iff'],['open','closed'],['same','sub','disj'],['meet','join'],['cl','int','neg']])
    if(group.includes(t[0]))for(const k of group)if(k!==t[0])yield [[k,...t.slice(1)],'Sostituisci con '+k];
   if(['not','cl','int','neg'].includes(t[0]))yield [t[1],'Rimuovi '+t[0]];
  }
  for(const k of ['cl','int','neg','not'])yield [[k,t],'Applica '+k];
 }
}
function* options(root,path,gens){
 const idx=path.split('.').slice(1).map(Number);
 const target=idx.reduce((a,i)=>a[i],root);
 const seen=new Set([print(root)]);
 for(const [next,label] of localMoves(target,{swap:true,domains:true,flip:true,structural:true})){
  const replace=(node,d)=>d===idx.length?next:node.map((x,i)=>i===idx[d]?replace(x,d+1):x);
  const tree=replace(root,0),source=print(tree);
  if(seen.has(source)||source.length>2400)continue;
  try{validate(tree,gens)}catch{continue}
  seen.add(source);
  yield {tree,source,label,...describe(root,path,next)};
 }
}
function* mutations(t,cfg,path='0'){
 for(const [next,label] of localMoves(t,cfg))yield [next,label,path];
 if(!Array.isArray(t))return;
 if(cfg.gens.has(t[0])){
  const opts=cfg.gens.get(t[0]).options;
  for(let i=0;i<opts.length;i++)yield [fill(opts[i],new Map([['$a',t[1]]])),t[0]+' · '+(i+1),path];
 }
 for(const r of cfg.defs){
  const e=new Map();
  if(match(r.from,t,e))yield [fill(r.to,e),r.name,path];
 }
 for(let i=quant(t)?3:1;i<t.length;i++){
  for(const [u,label,pos] of mutations(t[i],cfg,path+'.'+i)){
   const a=t.slice();a[i]=u;yield [a,label,pos];
  }
 }
}
function model(m){
 const full=(1<<m.length)-1, S=Array.from({length:full+1},(_,i)=>i),X=m.map((_,i)=>i);
 const interior=S.map(s=>m.reduce((v,o,i)=>(o&s)===o?v|(1<<i):v,0));
 const O=S.filter(s=>interior[s]===s),C=O.map(s=>s^full);
 // A family is a mask indexed by subset masks. Never enumerate beyond 3 points.
 const F=m.length<=3?Array.from({length:2**S.length},(_,i)=>i):null;
 const unions=F?.map(f=>S.reduce((a,b)=>f&(1<<b)?a|b:a,0));
 return {m,X,O,C,S,F,unions,full,interior};
}
const models=spaces.map(model);
function decide(tree,s,budget){
 const env=new Map();
 function ev(a){
  if(--budget.left<0)throw LIMIT;
  if(typeof a==='string')return env.get(a);
  const [op,x,y,z]=a;
  if(quant(a)){
   if(y==='F'&&!s.F)throw LIMIT;
   let all=op==='all';
   for(const v of s[y]){env.set(x,v);if(ev(z)!==all)return !all}
   return all;
  }
  const u=ev(x);
  switch(op){
   case '@union':return s.unions[u];
   case '@member':return Boolean(ev(y)&(1<<u));
   case 'and':return u&&ev(y);case 'or':return u||ev(y);case 'imp':return !u||ev(y);
   case 'not':return !u;case 'iff':case 'eq':case 'same':return u===ev(y);
   case 'in':return Boolean((1<<u)&ev(y));case 'sub':return (u&~ev(y))===0;
   case 'disj':return (u&ev(y))===0;case 'cl':return s.full^s.interior[s.full^u];
   case 'int':return s.interior[u];case 'neg':return s.full^u;case 'sing':return 1<<u;
   case 'meet':return u&ev(y);case 'join':return u|ev(y);
   case 'open':return s.interior[u]===u;case 'closed':return s.interior[s.full^u]===(s.full^u);
   default:fail('Operatore non gestito');
  }
 }
 return ev(tree);
}
const LIMIT=Symbol();
function witness(s){
 return {n:s.m.length,opens:s.O.map(o=>s.X.filter(i=>(1<<i)&o))};
}
function compile(c){
 if(!c||typeof c!=='object')fail('Esperimento mancante.');
 for(const [key,min,max] of [['depth',0,10],['max',1,250],['size',1,5]]){
  if(!Number.isInteger(c[key])||c[key]<min||c[key]>max)fail('Limite non valido: '+key)
 }
 const gens=grammar(c.grammar||'');
 const root=validate(parse(c.source),gens),goal=c.goal?.trim()?validate(parse(c.goal),gens):root;
 function family(t){return Array.isArray(t)&&((quant(t)&&t[2]==='F')||t.slice(1).some(family))}
 const familyMode=family(root)||family(goal);
 return {root,goal,gens,familyMode,modelSize:familyMode?Math.min(c.size,3):c.size,structural:c.structural===true,defs:rules(c.rules||''),swap:c.swap===true,flip:c.flip===true,domains:c.domains===true};
}
function* run(c,resume=null,interval=0){
 const cfg=compile(c),pool=models.filter(s=>s.m.length<=cfg.modelSize);
 const identity=c.reduction==="canonical-v1"?key:print;
 // State comes only from the browser's own current campaign, never an imported verdict.
 const q=resume?structuredClone(resume.queue):[{tree:cfg.root,parent:null,depth:0,move:'Radice',path:'0'}];
 const seen=new Map(q.map((v,i)=>[identity(v.tree),i]));
 const signatures=new Map(resume?.signatures||[]),edges=resume?structuredClone(resume.edges):[];
 let skipped=resume?.skipped??0,cut=resume?.cut??false,used=resume?.used??0;
 function signature(t){
  let bits='',budget={left:3000000};
  for(let m of pool){
   try{bits+=decide(t,m,budget)?'1':'0'}catch(e){if(e!==LIMIT)throw e;bits=bits.padEnd(pool.length,'?');break}
  }
  used+=3000000-budget.left;return bits;
 }
 const target=resume?.target??signature(concrete(cfg.goal,cfg.gens));
 for(let id=resume?.next??0;id<q.length;id++){
  const item=q[id],resolved=concrete(item.tree,cfg.gens),bits=signature(resolved);
  if(!bits.includes('?')&&!signatures.has(bits))signatures.set(bits,signatures.size+1);
  function check(a,b){
   let unknown=false;
   for(let i=0;i<a.length;i++){
    if(a[i]==='1'&&b[i]==='0')return {status:'refuted',witness:witness(pool[i])};
    if(a[i]!=='0'&&b[i]!=='1'&&(a[i]==='?'||b[i]==='?'))unknown=true;
   }
   return {status:unknown?'unknown':'bounded'};
  }
  const row={id,parent:item.parent,depth:item.depth,move:item.move,path:item.path,formula:print(resolved),pattern:print(item.tree),
   bits,group:signatures.get(bits)||null,count:bits.split('1').length-1,total:pool.length,
   forward:check(bits,target),back:check(target,bits)};
  if(item.parent!==null){
   const next=item.path.split('.').slice(1).reduce((a,i)=>a[i],item.tree);
   row.transformation=describe(q[item.parent].tree,item.path,next);
  }
  function* expand(parent){
   for(let [t,move,pos] of mutations(q[parent].tree,cfg)){
    try{validate(t,cfg.gens)}catch(_){skipped++;continue}
    const k=identity(t);
    if(print(t).length>2400){skipped++;continue}
    if(!seen.has(k)){
     if(q.length>=c.max){cut=true;continue}
     seen.set(k,q.length);q.push({tree:t,parent,depth:item.depth+1,move,path:pos});
     yield k;
    }
    if(edges.length<5000)edges.push([parent,seen.get(k),move,pos]);else cut=true;
   }
  }
  if(item.depth<c.depth){
   if(c.strategy!=='profiles-v1'){
    for(const _ of expand(id)){}
   }else{
    item.group=row.group;
    item.variable=row.count>0&&row.count<row.total;
    // At a level boundary all parent profiles are known. Child IDs stay stable.
    if(id===q.length-1){
     const represented=new Set(),parents=[];
     for(let i=0;i<=id;i++){
      const v=q[i];
      if(v.depth!==item.depth)continue;
      const rank=v.group===null?3:represented.has(v.group)?2:v.variable?0:1;
      represented.add(v.group);
      parents.push({i,rank})
     }
     let turns=parents.sort((a,b)=>a.rank-b.rank||a.i-b.i).map(p=>expand(p.i));
     while(turns.length)turns=turns.filter(it=>!it.next().done)
    }
   }
  }
  const event={row,queued:q.length};
  if(interval>0&&id+1<q.length&&used<=60000000&&(id===0||(id+1)%interval===0)){
   event.cursor={next:id+1,queue:structuredClone(q),signatures:[...signatures],edges:structuredClone(edges),skipped,cut,used,target};
  }
  yield event;
  if(used>60000000&&id+1<q.length){cut=true;break}
 }
 yield {done:true,cut,skipped,edges,target,modelSize:cfg.modelSize,models:pool.length,used};
}
function minimumCover(m,f){
 if(!m.F?.includes(f))throw Error('Famiglia fuori dominio');
 if(m.unions[f]!==m.full)return null;
 const cost=g=>m.S.filter(a=>g&(1<<a)).length;
 let best=f;
 for(const g of m.F){
  if((g&f)===g&&m.unions[g]===m.full&&cost(g)<cost(best))best=g
 }
 return best
}
return {minimumCover,key,options,describe,compile,run,print,validate,parse,models,decide,concrete};
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDA;
