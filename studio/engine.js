"use strict";
// MDA/1. Immutable syntax trees. No eval, dynamic imports or executable user text.
function MDA(spaces){
const operators={and:'bb',or:'bb',imp:'bb',iff:'bb',not:'b',in:'ps',eq:'pp',sub:'ss',disj:'ss',same:'ss',open:'s',closed:'s',cl:'s',int:'s',neg:'s',meet:'ss',join:'ss',sing:'p'};
const ret={cl:'s',int:'s',neg:'s',meet:'s',join:'s',sing:'s'};
const fail=m=>{throw new Error(m)};
const print=t=>Array.isArray(t)?'('+t.map(print).join(' ')+')':t;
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
   return parts;
  }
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
   if(++q>10||a.length!==4||typeof x!=='string'||!(/^[a-zA-Z]/.test(x))||ctx.has(x)||!['X','O','C','S'].includes(k))
    fail('Quantificatore non valido. Usa (all x X formula) con variabile nuova. Massimo 10 quantificatori.');
   if(visit(b,new Map(ctx).set(x,k==='X'?'p':'s'),d+1)!=='b')fail('Serve una proposizione dopo il quantificatore.');
   return 'b';
  }
  if(gens.has(op)){
   const typ=gens.get(op).sort;
   if(a.length!==2||visit(x,ctx,d+1)!==typ)fail('Tipo non valido per '+op);
   return typ;
  }
  if(!Object.hasOwn(operators,op))fail('Operatore sconosciuto: '+op);
  let args=a.slice(1).map(z=>visit(z,ctx,d+1)).join('');
  if(args!==operators[op])fail('Argomenti errati per '+op+' (attesi '+operators[op]+': p punto, s insieme, b proposizione).');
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
function* mutations(t,cfg,path='0'){
 if(!Array.isArray(t))return;
 if(quant(t)){
  const [op,v,k,b]=t;
  if(cfg.swap&&quant(b)&&b[0]!==op)yield [[b[0],b[1],b[2],[op,v,k,b[3]]],'Scambia '+v+' / '+b[1],path];
  if(cfg.flip)yield [[op==='ex'?'all':'ex',v,k,b],'Inverti '+op+' '+v,path];
  if(cfg.domains&&k!=='X')for(let kind of ['O','C','S'])if(k!==kind)yield [[op,v,kind,b],k+' → '+kind+' per '+v,path];
 }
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
 return {m,X,O,C,S,full,interior};
}
const models=spaces.map(model);
function decide(tree,s,budget){
 const env=new Map();
 function ev(a){
  if(--budget.left<0)throw LIMIT;
  if(typeof a==='string')return env.get(a);
  const [op,x,y,z]=a;
  if(quant(a)){
   let all=op==='all';
   for(const v of s[y]){env.set(x,v);if(ev(z)!==all)return !all}
   return all;
  }
  const u=ev(x);
  switch(op){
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
 return {root,goal,gens,defs:rules(c.rules||''),swap:c.swap===true,flip:c.flip===true,domains:c.domains===true};
}
function* run(c){
 const cfg=compile(c),pool=models.filter(s=>s.m.length<=c.size);
 const q=[{tree:cfg.root,parent:null,depth:0,move:'Radice',path:'0'}],seen=new Map([[print(cfg.root),0]]);
 const signatures=new Map(),edges=[];
 let skipped=0,cut=false,used=0;
 function signature(t){
  let bits='',budget={left:3000000};
  for(let m of pool){
   try{bits+=decide(t,m,budget)?'1':'0'}catch(e){if(e!==LIMIT)throw e;bits=bits.padEnd(pool.length,'?');break}
  }
  used+=3000000-budget.left;return bits;
 }
 const target=signature(concrete(cfg.goal,cfg.gens));
 for(let id=0;id<q.length;id++){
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
  if(item.depth<c.depth){
   for(let [t,move,pos] of mutations(item.tree,cfg)){
    try{validate(t,cfg.gens)}catch(_){skipped++;continue}
    const k=print(t);
    if(k.length>2400){skipped++;continue}
    if(!seen.has(k)){
     if(q.length>=c.max){cut=true;continue}
     seen.set(k,q.length);q.push({tree:t,parent:id,depth:item.depth+1,move,path:pos});
    }
    if(edges.length<5000)edges.push([id,seen.get(k),move,pos]);else cut=true;
   }
  }
  yield {row,queued:q.length};
  if(used>60000000&&id+1<q.length){cut=true;break}
 }
 yield {done:true,cut,skipped,edges,target,models:pool.length,used};
}
return {compile,run,print,validate,parse,models,decide,concrete};
}
if(typeof module!=='undefined'&&module.exports)module.exports=MDA;
