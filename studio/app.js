"use strict";
const $=id=>document.getElementById(id), engine=MDA(SPACES), remote=document.documentElement.dataset.runtime==='server';
const startRules='chiusura: (disj $a $b) => (disj (cl $a) $b)\nsimmetria: (disj $a $b) => (disj $b $a)';
const examples=[
 ["Hausdorff · T₂","(all x X (all y X\n  (ex U O (ex V O\n    (imp (not (eq x y))\n      (and (in x U) (and (in y V) (disj U V))))))))",startRules,"Hausdorff separation axioms topology","E se un solo aperto dovesse funzionare per tutti i punti y? Prova a scambiare ∀y ed ∃U."],
 ["Kolmogorov · T₀","(all x X (all y X (ex U O (ex V O\n (imp (not (eq x y)) (and (in x U)\n (and (in y V) (or (not (in y U)) (not (in x V))))))))))","rafforza: (or $a $b) => (and $a $b)","TD spaces locally closed singletons topology","Come cambia T₀ se scegli gli aperti prima di conoscere il secondo punto?"],
 ["Regolarità senza T₁","(all x X (all F C (ex U O (ex V O\n (imp (not (in x F)) (and (in x U)\n (and (sub F V) (disj U V))))))))",startRules,"regular spaces general topology separation","Prova a imporre che le chiusure degli intorni siano disgiunte."],
 ["Normalità senza T₁","(all A C (all B C (ex U O (ex V O\n (imp (disj A B) (and (sub A U)\n (and (sub B V) (disj U V))))))))",startRules,"normality separation closed sets topology","Che cosa accade se uno dei due chiusi diventa un sottoinsieme arbitrario?"],
 ["Algebra della chiusura","(all A S (same (cl (cl A)) (cl A)))","interno: (cl $a) => (int $a)\nduale: (int $a) => (neg (cl (neg $a)))","Kuratowski closure complement problem","Sostituisci chiusura e interno anche all’interno delle trasformazioni già generate."],
 ["Grammatica ricorsiva · Orbita","(all A S (same (Orbita A) A))","","Kuratowski closure complement topology","Quali composizioni di chiusura e complemento restituiscono sempre A? Prova a inserire anche l’interno nella grammatica.","gen Orbita S = (cl (Orbita $a)) | (neg (Orbita $a))"],
 ["Nuova formula","","","", "Scrivi la tua formula oppure carica una ricerca dalla cronologia."]
];
let job=null,worker=null,active=false,epoch=0,parentRef=null,selection=0;
const fields=['source','goal','rules','grammar','name','query'],flags=['swap','flip','domains','online'],numbers=['max','size','depth'];
const safeText=x=>typeof x==='string'?x:'';
function add(p,tag,s='',cls=''){let e=document.createElement(tag);e.className=cls;e.textContent=s;p.append(e);return e}
function button(p,text,fn,cls){let b=add(p,'button',text,cls);b.onclick=fn;return b}
const properties=FORMAL.corpus.map(({name,formula,query})=>[name,formula,query]);
for(const k of ['first','second','conclusion']){
 if(k==='second')add($(k),'option','Nessuna seconda ipotesi').value='-1';
 properties.forEach(([label],i)=>add($(k),'option',label).value=i);
}
$('first').value=3;$('second').value=0;$('conclusion').value=2;
function guidedPlan(t){
 const ops=new Set();
 let swap=false;
 function walk(a){
  if(!Array.isArray(a))return;
  ops.add(a[0]);
  if(['all','ex'].includes(a[0])&&['all','ex'].includes(a[3][0])&&a[0]!==a[3][0])swap=true;
  a.slice(1).forEach(walk)
 }
 walk(t);
 const rules=ops.has('disj')?[startRules]:[];
 for(const [a,b,name] of [['open','closed','chiudi_stato'],['closed','open','apri_stato'],['cl','int','interno'],['int','cl','chiusura']]){
  if(ops.has(a))rules.push(name+': ('+a+' $a) => ('+b+' $a)')
 }
 return {rules:rules.join('\n'),swap,domains:!swap,flip:!swap}
}

function guided(){
 const a=properties[+$('first').value],b=+$('second').value>=0?properties[+$('second').value]:null,c=properties[+$('conclusion').value];
 const name=a[0]+(b?' + '+b[0]:'')+' ⇒ '+c[0];
 const source=b?'(and '+a[1]+' '+b[1]+')':a[1];
 const cfg={
  name:name.slice(0,80),
  anchor:document.body.dataset.ready?Network.anchor:null,
  source,
  goal:c[1],
  grammar:'',
  ...guidedPlan(engine.parse(source)),
  depth:2,
  max:30,
  size:4,
  query:[a,b,c].filter(Boolean).map(x=>x[2]).join(' ') .slice(0,165)+' topology'
 };
 try{
  loadConfig(cfg);
 }catch(e){
  alertUser('Combinazione oltre i limiti di MDA/1 (max 10 quantificatori / 180 termini): '+e.message);
  return false;
 }
 $('objective').open=true;
 $('prompt').textContent='Apri Verifica per il confronto iniziale. Seleziona poi una variante per vedere che cosa è cambiato.';
 preview();
 return true;
}

$('compose').onclick=()=>{if(guided())$('parsed').scrollIntoView({block:'center'})};
$('direct').onclick=()=>{if(!active&&guided())$('go').click()};
function alertUser(m=''){$('alert').hidden=!m;$('alert').textContent=m;if(m)$('alert').scrollIntoView({block:'center'})}
function read(){
 const c={strategy:$('strategy').value,pairs:$('pairs').checked,structural:$('structural').checked,reduction:$('reduction').value,parentRef,anchor:document.body.dataset.ready?Network.anchor:null,version:'MDA/1'};
 for(const k of fields)c[k]=$(k).value.trim();
 for(const k of flags)c[k]=$(k).checked;
 for(const k of numbers)c[k]=Number($(k).value);
 if(edits.length&&edits.at(-1).after===c.source){
  const chain=edits.slice(-64);
  c.manual={initial:chain[0].before,steps:chain.map(({path,term})=>({path,term}))};
 }
 return c;
}
// Only accept a trace reconstructed from legal edits, never imported verdicts.
function restoreEdits(c){
 edits.length=redo.length=0;
 const trace=c.manual;
 if(!trace||!Array.isArray(trace.steps)||trace.steps.length>64)return;
 try{
  let before=trace.initial;
  const rebuilt=[];
  for(const step of trace.steps){
   if(typeof step.path!=='string'||!/^0(?:\.[123]){0,32}$/.test(step.path))return;
   const {root,gens}=engine.compile({...c,source:before});
   const move=[...engine.options(root,step.path,gens)].find(m=>m.after===step.term);
   if(!move)return;
   rebuilt.push({before,after:move.source,path:move.path,term:move.after,label:move.label+' @ '+move.path});
   before=move.source;
  }
  if(before===c.source)edits.push(...rebuilt);
 }catch{edits.length=0}
}
function freshLab(){
 if(!job||active)return;
 job=null;resetResults();$('listBox').hidden=true;$('welcome').hidden=false;
 $('verify').replaceChildren();$('download').disabled=true;
 for(const k of ['num','classes','counter'])$(k).textContent='0';
 $('info').textContent=$('state').textContent='';$('progress').style.width='0%'
}
function continuation(config,r,id,name){
 const source=r.pattern||r.formula;
 const c={...config,manual:undefined,source,name,online:false,parentRef:id,anchor:id};
 if(config.guide||config.depth===0||config.max===1){
  Object.assign(c,guidedPlan(engine.parse(source)),{guide:undefined,goal:'',structural:true,
   swap:true,domains:true,flip:true,reduction:'canonical-v1',pairs:true,depth:1,max:50})
 }
 return c
}
function loadConfig(c){
 engine.compile(c);freshLab();
 restoreEdits(c);
 $('pairs').checked=c.pairs!==false;
 $('structural').checked=c.structural===true;
 $('strategy').value=c.strategy==='profiles-v1'?c.strategy:'levels';$('strategy').onchange();
 $('reduction').value=c.reduction||'canonical-v1';
 if(document.body.dataset.ready)Network.anchorTo(c.anchor);
 for(const k of fields)$(k).value=safeText(c[k]);
 for(const k of flags)$(k).checked=k!=='online'&&c[k]===true;
 for(const k of numbers)$(k).value=c[k];
 $('lookup').value=$('query').value;parentRef=c.parentRef||null;
 $('preset').value=examples.length-1;preview()
}
function math(t){
 if(typeof t==='string')return t;
 const [op,x,y,z]=t;
 if(op==='all'||op==='ex')return (op==='all'?'∀':'∃')+x+'∈'+({X:'X',O:'τ',C:'C',S:'℘(X)',F:'℘(℘(X))'})[y]+' '+math(z);
 const sym={'@member':'∈',and:'∧',or:'∨',imp:'⇒',iff:'⇔',in:'∈',eq:'=',sub:'⊆',same:'=',meet:'∩',join:'∪'};
 if(op==='disj')return '('+math(x)+' ∩ '+math(y)+' = ∅)';
 if(sym[op])return '('+math(x)+' '+sym[op]+' '+math(y)+')';
 if(op==='@union')return '⋃('+math(x)+')';
 if(op==='sing')return '{'+math(x)+'}';
 return ({not:'¬',neg:'X ∖ ',open:'Aperto',closed:'Chiuso'}[op]||op)+'('+math(x)+')'
}
let viewLang='formal'; // 'formal' | 'human' | 'code'

function human(t){
 if(typeof t==='string')return t;
 const [op,x,y,z]=t;
 const dom={X:'punto',O:'aperto',C:'chiuso',S:'sottoinsieme',F:'famiglia di sottoinsiemi'};
 if(op==='all')return 'per ogni '+dom[y]+' '+x+', '+human(z);
 if(op==='ex')return (y==='F'?'esiste una ':'esiste un ')+dom[y]+' '+x+' tale che '+human(z);
 if(op==='not'){
  if(Array.isArray(x)){
   if(x[0]==='eq')return human(x[1])+' ≠ '+human(x[2]);
   if(x[0]==='in')return human(x[1])+' non appartiene a '+human(x[2]);
   if(x[0]==='disj')return human(x[1])+' e '+human(x[2])+' si intersecano';
   if(x[0]==='sub')return human(x[1])+' non è contenuto in '+human(x[2]);
   if(x[0]==='same')return human(x[1])+' ≠ '+human(x[2]);
  }
  return 'non vale che ('+human(x)+')';
 }
 switch(op){
  case 'and':return '('+human(x)+' e '+human(y)+')';
  case 'or':return '('+human(x)+' oppure '+human(y)+')';
  case 'imp':return '(se '+human(x)+', allora '+human(y)+')';
  case 'iff':return '('+human(x)+' se e solo se '+human(y)+')';
  case '@union':return 'l’unione dei membri di '+human(x);
  case '@member':return human(x)+' appartiene alla famiglia '+human(y);
  case 'in':return human(x)+' appartiene a '+human(y);
  case 'eq':return human(x)+' = '+human(y);
  case 'sub':return human(x)+' è contenuto in '+human(y);
  case 'same':return human(x)+' coincide con '+human(y);
  case 'disj':return human(x)+' e '+human(y)+' sono disgiunti';
  case 'open':return human(x)+' è aperto';
  case 'closed':return human(x)+' è chiuso';
  case 'sing':return 'il singoletto {'+human(x)+'}';
  case 'cl':return 'la chiusura di '+human(x);
  case 'int':return 'l’interno di '+human(x);
  case 'neg':return 'il complementare di '+human(x);
  case 'meet':return '('+human(x)+' ∩ '+human(y)+')';
  case 'join':return '('+human(x)+' ∪ '+human(y)+')';
  default:return op+'('+human(x)+')';
 }
}

function formatFormula(t){
 if(viewLang==='code')return engine.print(t);
 if(viewLang==='human')return human(t);
 return math(t);
}
const edits=[];
try{
 const saved=localStorage.getItem('mda.notation');
 if(['human','formal','code'].includes(saved))viewLang=saved
}catch{}
$('notation').value=viewLang;
$('notation').onchange=()=>{
 try{localStorage.setItem('mda.notation',$('notation').value)}catch{}
 if(document.body.dataset.ready)queueMicrotask(()=>{Network.card();if(!$('library').hidden)Network.library()});
 viewLang=$('notation').value;preview();if(job)render()
};
const redo=[];
function syncEdits(){
 const value=$('source').value;
 if(edits.length&&edits.at(-1).after!==value)edits.length=0;
 if(redo.length&&redo.at(-1).before!==value)redo.length=0;
 $('undoMove').disabled=!edits.length;
 $('redoMove').disabled=!redo.length;
 $('historyMoves').textContent=(edits.length>64?'Nell’archivio saranno salvate le ultime 64 mosse. ':'')+edits.map(m=>m.label).join(' → ');
}
function travel(from,to,k){
 syncEdits();
 if(!from.length)return;
 const m=from.pop();to.push(m);$('source').value=m[k];preview()
}
$('undoMove').onclick=()=>travel(edits,redo,'before');
$('redoMove').onclick=()=>travel(redo,edits,'after');
function explain(p,m){
 const effect={strengthen:'Rafforzamento',weaken:'Indebolimento',unknown:'Effetto da verificare'};
 const polarity={positive:'positiva',negative:'negativa',mixed:'mista'};
 add(p,'span',effect[m.effect]+' · polarità '+polarity[m.polarity],'effect '+m.effect);
 add(p,'p',m.reason,'note');
 if(m.effect!=='unknown')add(p,'p',m.effect==='strengthen'?'La variante implica la formula precedente.':'La formula precedente implica la variante.','note')
}
function editor({root,gens}){
 const initial=$('source').value;
 function visit(t,path){
  const [op,v,d]=typeof t==='string'?[t]:t;
  const quant=op==='all'||op==='ex';
  const names={'@member':'membro di','@union':'⋃',cl:'chiusura',int:'interno',neg:'complemento',and:'∧',or:'∨',not:'¬',in:'∈',eq:'=',same:'=',disj:'disgiunti',sub:'⊆',imp:'⇒',iff:'⇔',closed:'chiuso',open:'aperto',meet:'∩',join:'∪',sing:'{·}'};
  const label=quant?(op==='all'?'∀':'∃')+v+' ∈ '+d:Object.hasOwn(names,op)?names[op]:op;
  const item=button($('branches'),label,()=>{
   for(const b of $('branches').children)b.setAttribute('aria-pressed',String(item===b));
   const pane=$('choices');pane.replaceChildren();
   add(pane,'div','TERMINE · '+path,'eyebrow');
   add(pane,'p',formatFormula(t),'math');
   const options=[...engine.options(root,path,gens)];
   const pool=engine.models.filter(m=>m.X.length<=3);
   function profile(tree){
    const expr=engine.concrete(tree,gens),budget={left:30000};
    return pool.map(m=>{try{return engine.decide(expr,m,budget)}catch{return null}})
   }
   const base=profile(root);
   for(const m of options){
    const bits=profile(m.tree);
    m.changed=bits.filter((b,i)=>b!==null&&base[i]!==null&&b!==base[i]).length;
    m.count=bits.filter((b,i)=>b!==null&&base[i]!==null).length;
    m.score=m.changed+Number(bits.includes(true)&&bits.includes(false))*pool.length;
   }
   options.sort((a,b)=>b.score-a.score);
   if(options.length)add(pane,'p','Prima le varianti con casi veri e falsi, poi quelle che distinguono più spazi fino a 3 punti.','note');
   else add(pane,'p','Nessuna mossa locale disponibile per questo termine.');
   for(const m of options){
    const line=add(pane,'details');
    const summary=add(line,'summary',m.label);
    add(summary,'span',m.changed+' / '+m.count+' diversi','rank');
    explain(line,m);add(line,'p',formatFormula(m.tree),'math');
    button(line,'Applica',()=>{
     edits.push({before:initial,after:m.source,path:m.path,term:m.after,label:m.label+' @ '+path});redo.length=0;
     $('source').value=m.source;preview()
    },'primary');
   }
  });
  item.dataset.path=path;item.title=path+' · '+engine.print(t);
  item.style.setProperty('--level',Math.min(6,path.split('.').length-1));
  if(Array.isArray(t))for(let i=quant?3:1;i<t.length;i++)visit(t[i],path+'.'+i);
 }
 visit(root,'0')
}
function witnessView(p,w){
 if(!w.n){add(p,'p','Spazio vuoto. Non ci sono punti da selezionare.','note');return}
 const box=add(p,'section','','witness');
 add(box,'b','Intorni minimi');
 const points=add(box,'div','','chips'),desc=add(box,'p','','note');
 const xs=Array.from({length:w.n},(_,i)=>i);
 function select(x){
  const containing=w.opens.filter(u=>u.includes(x));
  const minimal=xs.filter(y=>containing.every(u=>u.includes(y)));
  for(const [i,b] of [...points.children].entries()){
   b.classList.toggle('inside',minimal.includes(i));
   b.setAttribute('aria-pressed',String(i===x));
  }
  desc.textContent='Ogni aperto che contiene '+x+' contiene tutti i punti di {'+minimal.join(', ')+'}. Seleziona un punto per confrontare gli intorni.'
 }
 for(const x of xs)button(points,String(x),()=>select(x));
 select(0)
}
function preview(){
 syncEdits();
 $('familyLimit').hidden=true;
 $('branches').replaceChildren();$('choices').replaceChildren();
 try{const spec=engine.compile(read());$('familyLimit').hidden=!spec.familyMode;$('parsed').textContent=formatFormula(spec.root);editor(spec)}
 catch(e){$('parsed').textContent=e.message}
}
$('strategy').onchange=()=>{$('strategyHint').hidden=$('strategy').value!=='profiles-v1'};
function preset(){
 $('strategy').value='levels';$('strategy').onchange();
 freshLab();
 edits.length=redo.length=0;
 $('raw').open=+$('preset').value===examples.length-1;
 if(document.body.dataset.ready)Network.anchorTo(null);
 $('objective').open=false;
 const [name,source,rules,q,hint,grammar]=examples[+$('preset').value];
 $('grammar').value=grammar||'';$('name').value=name;$('source').value=source;$('rules').value=rules;$('goal').value='';
 $('lookup').value=$('query').value=q;$('prompt').textContent=hint;
 $('swap').checked=true;$('flip').checked=$('domains').checked=$('online').checked=false;
 parentRef=null;preview();
}
examples.forEach(([s],i)=>add($('preset'),'option',s).value=i);
$('preset').onchange=preset;$('preset').value='0';preset();
for(let k of [...fields,...numbers])$(k).oninput=preview;
$('query').oninput=()=>{$('lookup').value=$('query').value};
$('empty').onclick=()=>{$('rules').value='';preview()};
$('addrule').onclick=()=>{
 const rule='duale'+($('rules').value.split('\n').length+1)+': (cl $a) => (neg (int (neg $a)))';
 $('rules').value=($('rules').value.trim()+'\n'+rule).trim();preview()
};
$('mode').textContent=remote?'Server · archivio SQLite':'Sul dispositivo · pagina locale';
$('help').onclick=()=>$('manual').showModal();
document.querySelectorAll('[data-close]').forEach(b=>b.onclick=()=>b.closest('dialog').close());
function tab(id){
 for(const b of document.querySelectorAll('[data-tab]')){
  $(b.dataset.tab).hidden=b.dataset.tab!==id;
  b.classList.toggle('chosen',b.dataset.tab===id);
 }
 if(id==='verify')inspect(selection);
}
document.querySelectorAll('[data-tab]').forEach(b=>b.onclick=()=>tab(b.dataset.tab));
function api(url,payload){
 return fetch('/api/'+url,payload?{method:'POST',headers:{'Content-Type':'application/json','X-MDA':'studio'},body:JSON.stringify(payload)}:{cache:'no-store'}).then(async r=>{
  const j=await r.json();if(!r.ok)throw Error(j.error||'Errore del server');return j
 })
}
const different=r=>r.forward.status==='refuted'||r.back.status==='refuted';
const stages={running:'IN CORSO',done:'CONCLUSO',stopped:'FERMATO',interrupted:'INTERROTTO',error:'ERRORE'};
function busy(v){
 active=v;$('go').disabled=v;$('direct').disabled=v;$('stop').disabled=!v;
 $('go').textContent=v?'Esplorazione in corso…':'Avvia esplorazione →'
}
function drawMap(rs){
 const board=$('graph'),svg=document.createElementNS('http://www.w3.org/2000/svg','svg');
 const counts=new Map(),positions=[];
 const el=(name,attrs,parent=svg)=>{
  const e=document.createElementNS(svg.namespaceURI,name);
  for(const [k,v] of Object.entries(attrs))e.setAttribute(k,v);
  parent.append(e);return e
 };
 const maxDepth=Math.max(0,...rs.map(r=>r.depth));
 const width=Math.max(350,(1+maxDepth)*112),rowsCount=new Array(maxDepth+1).fill(0);
 rs.forEach(r=>rowsCount[r.depth]++);
 const height=Math.max(156,Math.max(...rowsCount)*39+44);
 svg.setAttribute('width',width);svg.setAttribute('height',height);
 svg.setAttribute('role','group');svg.setAttribute('aria-label','Albero di prima derivazione');
 rowsCount.forEach((v,i)=>{el('text',{x:54+112*i,y:18,'text-anchor':'middle',fill:'#48645c','font-size':11}).textContent='Livello '+i});
 for(const r of rs){
  const n=counts.get(r.depth)||0;counts.set(r.depth,n+1);
  const x=54+112*r.depth,y=34+(n+.5)*(height-40)/rowsCount[r.depth];
  positions.push([x,y]);
  if(r.parent!==null){
   const [u,v]=positions[r.parent],mid=(x+u)/2;
   el('path',{d:'M'+u+' '+v+' C'+mid+' '+v+' '+mid+' '+y+' '+x+' '+y,fill:'none',stroke:'#9ab3a4','stroke-width':1.1});
  }
 }
 for(const r of rs){
  const [x,y]=positions[r.id];
  const g=el('g',{transform:'translate('+x+','+y+')',tabindex:'0',role:'button','aria-label':'Nodo '+r.id+' '+r.move});
  g.style.cursor='pointer';
  el('title',{},g).textContent=r.move+' · '+formatFormula(engine.parse(r.formula));
  el('rect',{x:-24,y:-13,width:48,height:26,rx:9,fill:r.id===0?'#163a36':different(r)?'#ffd8b9':!r.group?'#e1e4e6':'#d5e9c7'},g);
  el('text',{x:0,y:4,'text-anchor':'middle',fill:r.id===0?'white':'#173e38','font-size':12},g).textContent='#'+r.id;
  g.onclick=()=>{selection=r.id;tab('verify')};
  g.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();g.onclick()}};
 }
 board.replaceChildren(svg);
}

$('mapBox').ontoggle=()=>{if(job&&$('mapBox').open)drawMap(job.rows)};
function render(){
 const rs=job.rows,summary=job.summary;
 $('state').textContent=stages[job.status]||'';
 $('num').textContent=rs.length;
 $('classes').textContent=new Set(rs.map(r=>r.group).filter(Boolean)).size;
 $('counter').textContent=rs.filter(different).length;
 $('runTitle').textContent=job.config.name||'Esplorazione';
 $('download').disabled=!rs.length;
 $('progress').style.width=(job.status==='done'?100:100*rs.length/Math.max(1,job.queued||rs.length))+'%';
 const skipped=rs.filter(r=>r.bits.includes('?')).length;
 $('info').textContent=job.error||[rs.length?(rs[0].total+' spazi per formula · '+skipped+' valutazioni parziali'):'Inizializzazione…',
  summary?(summary.cut?'Limite raggiunto. Restano rami non esplorati.':'Frontiera esaurita entro i limiti impostati.')+' '+summary.skipped+' sostituzioni scartate.':'',
  job.status==='running'?'Nodi in coda: '+Math.max(0,(job.queued||0)-rs.length):'',
  job.searchError||'',job.config.parentRef?'Origine: '+job.config.parentRef:''].filter(Boolean).join(' · ');
 $('welcome').hidden=true;$('listBox').hidden=false;
 const list=$('rows'),scroll=list.scrollTop, seen=new Set(),filter=$('filter').value;
 list.replaceChildren();
 const best=filter==='best';
 const shown=best?MDAResearch(engine,MDACheck(engine)).recommend(rs):rs;
 if(best&&shown.length)add(list,'p','Fino a tre profili diversi dalla partenza. Due verificatori concordano sul controesempio. Scegli «Tutti» per vedere ogni ramo.','note');
 for(const r of shown){

  if(filter==='different'&&!different(r)||filter==='unknown'&&!r.bits.includes('?')||filter==='profiles'&&r.group&&seen.has(r.group))continue;
  seen.add(r.group);
  let b=button(list,'',()=>{selection=r.id;tab('verify')},'node'+(different(r)?' hit':''));
  b.style.marginLeft=Math.min(r.depth,5)*5+'px';b.style.width='calc(100% - '+Math.min(r.depth,5)*5+'px)';
  add(b,'span',r.id===0?'Formula iniziale':'Variante '+r.id+' · '+r.move,'note');
  if(best){
   const target=job.config.goal?'l’obiettivo':'la formula iniziale';
   const f=r.evidence.forward?.status==='confirmed',g=r.evidence.back?.status==='confirmed';
   add(b,'div',f&&g?'Nessuna delle due formule implica l’altra.':f?'La variante può valere anche quando '+target+' non vale.':'Può valere '+target+' senza che valga la variante.','passage')
  }
  add(b,'div',formatFormula(engine.parse(r.formula)),'math');
  const route=proofRoutes(job)[r.id];
  if(route?.forward||route?.back)add(b,'span',route.forward&&route.back?'Equivalenza da verificare':route.forward?'Prova proposta · partenza ⇒ variante':'Prova proposta · variante ⇒ partenza','badge');
  if(finiteGap.match(r.formula))add(b,'span','T₁ ⇒ variante · controesempio solo infinito','badge warn');
  add(b,'span',r.count+'/'+r.total+' veri · '+(r.group?'profilo '+r.group:'parziale')+(different(r)?' · testimone':''),'badge'+(different(r)?' warn':''));
 }
 if(!list.children.length)add(list,'p',rs.length?'Nessun nodo con questo filtro.':'In attesa del primo nodo…','note');
 list.scrollTop=scroll;
 if($('mapBox').open)drawMap(rs);
 if(!$('verify').hidden)inspect(selection)
}
$('filter').onchange=()=>{if(job)render()};
const corpusByBinding=new Map(),bindingWriter=MDALean(engine,null);
for(const [title,source] of properties){
 const tree=engine.validate(engine.parse(source)),key=bindingWriter.alphaKey(tree);
 if(!corpusByBinding.has(key))corpusByBinding.set(key,[]);
 corpusByBinding.get(key).push({title,source:engine.print(tree)})
}
function bindingPanel(box,row){
 const lean=bindingWriter,tree=engine.validate(engine.parse(row.formula));
 const matches=corpusByBinding.get(lean.alphaKey(tree));
 if(!matches)return;
 for(const {title,source} of matches){
  if(engine.print(tree)===source){
   add(box,'p','Formula del corpus · '+title,'badge');continue
  }
  const panel=add(box,'details');
  add(panel,'summary','Stessa formula con variabili rinominate · '+title);
  add(panel,'p','Ogni occorrenza rimane legata allo stesso quantificatore. I domini e l’ordine degli argomenti coincidono.');
  add(panel,'div',formatFormula(engine.parse(source)),'math');
  panel.ontoggle=()=>{
   if(!panel.open||panel.querySelector('button'))return;
   const sources=[row.formula,source],proof=lean.pathProof(sources);
   if(!proof?.equivalent)return;
   const code=proof.source();
   if(remote)button(panel,'Verifica la rinomina con Lean',()=>verifyLean(panel,{kind:'path',sources},code));
   button(panel,'Scarica la prova di equivalenza',()=>{
    const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([code],{type:'text/plain'}));
    a.download='MDA-equivalenza.lean';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2500)
   })
  }
 }
}
function compareCorpus(box,r){
 const d=add(box,'details');
 add(d,'summary','Confronta con il corpus · '+properties.length+' formule');
 d.ontoggle=()=>{
  if(!d.open||d.children.length>1)return;
  const lab=MDAResearch(engine,MDACheck(engine));
  let rows;
  try{rows=lab.compare(r.formula,properties)}catch{
   add(d,'p','Confronto incompleto. Riduci la complessità della formula.');return
  }
  add(d,'p','P indica la variante selezionata. Il confronto riguarda solo i '+rows[0].total+' modelli fino a 3 punti. Seleziona una proprietà per un confronto dedicato. Le famiglie sono limitate a tre punti.','note');
  for(const [status,label] of [['coincident','Stesso profilo finito'],['forward','Solo P ⇒ Q sul campione'],['back','Solo Q ⇒ P sul campione'],['distinct','Controesempi nei due versi']]){
   const group=rows.filter(v=>v.status===status);
   if(!group.length)continue;
   const block=add(d,'details');
   add(block,'summary',label+' · '+group.length);
   const list=add(block,'div','','chips');
   for(const v of group)button(list,v.title,()=>{
    if(active)return;
    const anchor='L-'+job.id+'-'+r.id;
    loadConfig({...job.config,manual:undefined,source:r.formula,goal:v.h,name:('P ⇒ '+v.title).slice(0,80),
     parentRef:job.id+' / #'+r.id,anchor,grammar:'',rules:'',depth:0,max:1,size:4,
     query:v.title+' topology',online:false});
    $('objective').open=true;Network.view('lab');$('go').click()
   });
  }
 }
}
const finiteGap=MDAFiniteGap(engine,FORMAL);
function gapPanel(box,hit){
 const panel=add(box,'details');
 add(panel,'summary','T₁ implica questa proprietà su ogni spazio finito. Cosa accade su ℕ?');
 add(panel,'p','Su uno spazio T₁ finito, ogni punto è chiuso. Qualunque insieme è quindi chiuso per unione finita e anche aperto per passaggio al complementare. Ne segue la proprietà indicata sotto.');
 add(panel,'div',formatFormula(engine.parse(hit.conclusion)),'math');
 add(panel,'p','Su ℕ con la topologia cofinita, ogni punto è chiuso. Il singoletto {0} è chiuso ma non aperto. Il suo complemento è aperto ma non chiuso. Due aperti non vuoti si intersecano sempre. La proprietà fallisce.');
 if(hit.proof==='splitGap'){
  add(panel,'b','Quando lo spazio deve essere infinito');
  add(panel,'p','Supponi che lo spazio sia T₁, abbia almeno due punti e che ogni coppia di aperti non vuoti si intersechi. Se fosse finito, due singoletti distinti sarebbero aperti non vuoti e disgiunti. È una contraddizione.');
  add(panel,'p','L’ipotesi sui due punti è essenziale. Uno spazio con un solo punto è T₁ e i suoi aperti non vuoti si intersecano sempre.','note');
 }else{
  const more=add(panel,'details');
  add(more,'summary','Come si dimostra che uno spazio è infinito?');
  more.addEventListener('toggle',()=>{
   if(!more.open||more.children.length>1)return;
   gapPanel(more,finiteGap.match(finiteGap.splitOpens));
   more.querySelector('details').open=true
  })
 }
 if(['closedGap','openGap','discGap','allClosedGap'].includes(hit.proof)){
  const strong=['discGap','allClosedGap'].includes(hit.proof);
  add(panel,'b',strong?'Classe 1 · spazio discreto':'Classe 2 · ogni aperto è anche chiuso');
  add(panel,'p',strong?'Per passaggio ai complementari, chiedere che ogni insieme sia aperto equivale a chiedere che ogni insieme sia chiuso.':'Per passaggio ai complementari, chiedere che ogni aperto sia chiuso equivale a chiedere che ogni chiuso sia aperto.');
  add(panel,'p','Le due classi sono distinte. Nello spazio di due punti con soli aperti ∅ e X, ogni aperto è chiuso ma i singoletti non sono aperti. Il file Lean contiene entrambe le equivalenze e questo esempio.');
 }
 add(panel,'p','Questo confronto con T₁ è indipendente dal campione e dall’obiettivo della ricerca.','note');
 const source=hit.source();
 if(remote)button(panel,'Verifica i due risultati con Lean',()=>verifyLean(panel,{kind:'gap',source:hit.conclusion},source));
 button(panel,'Scarica il teorema e il controesempio',()=>{
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([source],{type:'text/plain'}));
  a.download='MDA-finito-infinito.lean';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2500)
 })
}
const routeCache=new WeakMap();
function proofRoutes(run){
 if(run.status!=='done'||!run.rows.length)return [];
 if(!routeCache.has(run))routeCache.set(run,MDALean(engine,null).routes(run.rows,run.summary?.edges));
 return routeCache.get(run)
}
function batchPanel(box,run){
 const paths=proofRoutes(run).flatMap(r=>[r.forward,r.back]).filter(Boolean);
 if(!paths.length)return;
 const panel=add(box,'details');
 add(panel,'summary','Raccogli le implicazioni della campagna');
 add(panel,'p','Considera i percorsi tra la radice e le varianti per i quali Studio sa costruire una prova generale. Ogni passo comune viene scritto una sola volta. Se esistono entrambi i versi, il file include anche l’equivalenza.','note');
 const status=add(panel,'p','','note');
 button(panel,'Genera un unico file Lean',()=>{
  const bundle=MDALean(engine,null).batch(paths.map(ids=>ids.map(i=>run.rows[i].formula)));
  if(!bundle){status.textContent='Nessuna implicazione distinta da esportare.';return}
  status.textContent=bundle.nodes+' formule · '+bundle.edges+' passi distinti · '+bundle.targets+' implicazioni. File da verificare con Lean.';
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([bundle.source()],{type:'text/plain'}));
  a.download='MDA-implicazioni.lean';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2500)
 })
}
function pathPanel(box,anc){
 const routes=proofRoutes(job)[anc.at(-1).id];
 if(routes?.forward||routes?.back){
  for(const ids of [routes.forward,routes.back])if(ids)renderPath(box,ids.map(i=>job.rows[i]),true);
 }else renderPath(box,anc,false)
}
function renderPath(box,anc,directed){
 if(anc.length<2)return;
 const lean=MDALean(engine,MDACheck(engine));
 let proof,nodes;
 // Prefer a complete derivation. A change of direction can leave a provable suffix.
 for(let start=0;start<anc.length-1&&!proof;start++){
  for(const order of directed?[anc]:[anc.slice(start),anc.slice(start).reverse()]){
   const attempt=lean.pathProof(order.map(n=>n.formula));
   if(attempt){proof=attempt;nodes=order;break}
  }
 }
 if(!proof)return;
 const panel=add(box,'details');
 panel.open=nodes.length>2;
 const label=n=>n.id===0?'Partenza':'Variante '+n.id;
 add(panel,'summary','Prova generale proposta · '+label(nodes[0])+' ⇒ '+label(nodes.at(-1)));
 add(panel,'p','La conclusione riguarda ogni spazio topologico, anche vuoto o infinito. La verifica riguarda le formule concrete mostrate qui sotto.','note');
 if(nodes.length<anc.length)add(panel,'p','La deduzione copre solo il tratto indicato. I passaggi precedenti restano da verificare.','note');
 const list=add(panel,'ol');
 for(const n of nodes){
  const li=add(list,'li');
  add(li,'strong',label(n));
  add(li,'div',formatFormula(engine.parse(n.formula)),'math')
 }
 const source=proof.source(),data={kind:'path',sources:nodes.map(n=>n.formula)};
 const status=add(panel,'div');
 add(status,'p','Certificato generato. In attesa di verifica.','note');
 if(remote)button(panel,'Verifica la catena con Lean',async()=>{
  status.replaceChildren();await verifyLean(status,data,source)
 });
 button(panel,'Scarica la prova Lean',()=>{
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([source],{type:'text/plain'}));
  a.download='MDA-percorso-'+nodes[0].id+'-'+nodes.at(-1).id+'.lean';a.click();
  setTimeout(()=>URL.revokeObjectURL(a.href),2500)
 })
}
function samplePanel(block,run,row,forward){
 const goal=run.summary.goalFormula||engine.print(engine.concrete(engine.parse(run.config.goal||run.config.source),engine.compile(run.config).gens));
 const size=run.summary.modelSize;
 const [left,right]=forward?[row.formula,goal]:[goal,row.formula];
 const data={kind:'sample',left,right,size};
 const panel=add(block,'details');
 add(panel,'summary','Verifica sui '+run.summary.models+' modelli del campione');
 add(panel,'p','Lean controlla gli aperti e ricalcola l’implicazione su ciascuno spazio elencato. La prova vale solo per questa lista. Campioni grandi possono superare il tempo disponibile.','note');
 const source=()=>MDALean(engine,null).sample(data);
 if(remote)button(panel,'Verifica il campione con Lean',()=>verifyLean(panel,data,source()));
 button(panel,'Scarica la prova del campione',()=>{
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([source()],{type:'text/plain'}));
  a.download='MDA-campione-'+row.id+'-'+(forward?'andata':'ritorno')+'.lean';
  a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2500)
 })
}
function inspect(id){
 const box=$('verify');box.replaceChildren();let r=job?.rows[id];
 if(!r){add(box,'p','Avvia un esperimento e seleziona un nodo.');return}
 add(box,'div',id===0?'FORMULA INIZIALE':'VARIANTE '+id+' · '+r.move,'eyebrow');
 const path=add(box,'div','','path'),anc=[];
 for(let n=r;n;n=n.parent===null?null:job.rows[n.parent])anc.unshift(n);
 for(const n of anc)button(path,n.id===0?'Partenza':'→ '+n.move,()=>{selection=n.id;inspect(n.id)});
 if(r.transformation)explain(box,r.transformation);
 bindingPanel(box,r);
 pathPanel(box,anc);
 if(job.status==='done')batchPanel(box,job);
 const gap=finiteGap.match(r.formula);if(gap)gapPanel(box,gap);
 add(box,'h3','Variante');add(box,'div',formatFormula(engine.parse(r.formula)),'math');
 if(job.status==='done'){decisionPanel(box,r,job);compareCorpus(box,r)}
 const det=add(box,'details');add(det,'summary','Formula MDA/1 e provenienza');add(det,'pre',r.formula);
 if(r.pattern&&r.pattern!==r.formula){add(det,'b','Produzione espandibile');add(det,'pre',r.pattern)}
 if(job.config.grammar)add(det,'pre',job.config.grammar);
 add(det,'pre',job.config.rules||'Solo trasformazioni integrate.');
 add(det,'p','La posizione 0 indica la radice. Ogni numero successivo è l’indice di un argomento, partendo da 1.','note');
 add(box,'h3','Obiettivo');add(box,'div',formatFormula(engine.concrete(engine.parse(job.config.goal||job.config.source),engine.compile(job.config).gens)),'math');
 for(let [name,v] of [['Variante ⇒ obiettivo',r.forward],['Obiettivo ⇒ variante',r.back]]){
  const block=add(box,'div','','passage');add(block,'b',name);
  if(v.witness){
   const w=v.witness;
   add(block,'p','Implicazione falsa · '+w.n+' punti','badge warn');
   add(block,'div','Aperti: '+w.opens.map(a=>a.length?'{'+a.join(', ')+'}':'∅').join(', '),'math');
   witnessView(block,w);
   add(block,'p','Su questo spazio la premessa è vera e la conclusione è falsa.','note');
  }else add(block,'p',v.status==='unknown'?'Indeterminata. Superato il limite di valutazione.':'Nessun controesempio tra gli spazi esaminati. Non è una prova generale.','note');
  if(v.status==='bounded'&&job.status==='done'&&job.summary?.modelSize)samplePanel(block,job,r,v===r.forward);
 }
 if(job.summary?.goalFormula||r.evidence&&Object.keys(r.evidence).length){
  const review=add(box,'details');review.open=true;add(review,'summary','Controllo indipendente e logica');Network.proofPanel(review,r,job)
 }
 const extra=job.summary?.edges?.filter(([from,to])=>to===id&&from!==r.parent&&job.rows[from])||[];
 if(extra.length){
  const other=add(box,'details');add(other,'summary','Ulteriori derivazioni ('+extra.length+')');
  const links=add(other,'div','','path');
  for(const [from,,move,pos] of extra)button(links,'#'+from+' · '+move+' @ '+pos,()=>{selection=from;inspect(from)});
 }
 const controls=add(box,'div','','actions');
 if(job.status==='done'&&job.summary?.verifierVersion)button(controls,'Apri nella rete',()=>Network.openNode('L-'+job.id+'-'+r.id));
 button(controls,'Riparti da qui',()=>{
  if(active)return;
  loadConfig(continuation(job.config,r,'L-'+job.id+'-'+r.id,('Ramo '+r.id+' · '+job.config.name).slice(0,80)));
  $('objective').open=!!$('goal').value;$('raw').open=false;
  $('prompt').textContent='La variante scelta è ora il punto di partenza. Avvia la ricerca per esplorarne le conseguenze.';
  $('go').focus()
 },'primary');
 button(controls,'Usa come obiettivo',()=>{$('goal').value=r.formula;$('objective').open=true;preview();$('goal').focus()});
}
function records(){try{return JSON.parse(localStorage.getItem('mdastudio1')||'[]')}catch{return []}}
function persist(){
 try{
  let list=[job,...records().filter(x=>x.id!==job.id)].slice(0,12);
  while(list.length){
   try{localStorage.setItem('mdastudio1',JSON.stringify(list));return}catch{list.pop()}
  }
 }catch{}
 alertUser('Archivio locale non disponibile. Esporta la ricerca in JSON prima di chiudere.')
}
function showSources(items){
 $('papers').replaceChildren();$('searchState').textContent=items.length?items.length+' riferimenti bibliografici da confrontare. Verifica ipotesi e conclusioni nel testo prima di attribuire un precedente.':'Nessun riferimento restituito. La novità resta da verificare.';
 for(const i of items){
  const p=add($('papers'),'div','','passage');
  const title=i.title?.[0]||i.DOI||'Senza titolo';
  if(/^10\.\d{4,9}\//.test(i.DOI||'')){
   const a=add(p,'a',title);a.href='https://doi.org/'+encodeURI(i.DOI).replaceAll('#','%23');a.target='_blank';a.rel='noopener noreferrer';
  }else add(p,'b',title);
  add(p,'p',[i.author?.slice(0,3).map(a=>a.family||a.name).join(', '),i.issued?.['date-parts']?.[0]?.[0],i['container-title']?.[0],i.DOI].filter(Boolean).join(' · '),'note')
 }
}
async function search(q){
 if(!q)throw Error('Inserisci le parole chiave per Crossref.');
 if(remote)return api('search',{query:q});
 const r=await fetch('https://api.crossref.org/works?'+new URLSearchParams({'query.bibliographic':q,rows:6,select:'title,DOI,issued,author,container-title'}),{signal:AbortSignal.timeout(18000)});
 if(!r.ok)throw Error('Crossref · HTTP '+r.status);
 return (await r.json()).message.items
}
$('search').onclick=async()=>{
 const q=$('lookup').value.trim();$('papers').replaceChildren();$('searchState').textContent='Consultazione di Crossref…';$('search').disabled=true;
 try{showSources(await search(q))}catch(e){$('searchState').textContent='Ricerca non riuscita. '+e.message}
 finally{$('search').disabled=false}
};
function complete(){
 if(document.body.dataset.ready)Network.record(job).catch(e=>alertUser(e.message));
 if(job.status==='done'&&$('filter').value==='all'&&MDAResearch(engine,MDACheck(engine)).recommend(job.rows).length)$('filter').value='best';
 busy(false);render();
 if(job.papers)showSources(job.papers);
 if(job.searchError)$('searchState').textContent=job.searchError;
 if(job.error)alertUser(job.error)
}
async function poll(id,stamp){
 try{
  const fresh=await api('run/'+id);if(stamp!==epoch)return;
  job=fresh;
  if(job.status==='running'){busy(true);render();setTimeout(()=>poll(id,stamp),600)}
  else complete()
 }catch(e){busy(false);alertUser('Connessione interrotta. Riapri la cronologia per recuperare il processo. '+e.message)}
}
function portable(config){
 job={id:Date.now().toString(16),created:Date.now(),config,rows:[],status:'running'};
 const thisJob=job;render();
 const body=$('engine').textContent+'\nself.onmessage=e=>{try{const m=MDA(e.data.spaces);for(const r of MDAResearch(m,MDACheck(m)).run(e.data.config))postMessage(r)}catch(error){postMessage({error:error.message})}}';
 const url=URL.createObjectURL(new Blob([body],{type:'text/javascript'}));
 worker=new Worker(url);URL.revokeObjectURL(url);
 function end(){if(worker)worker.terminate();worker=null;persist();complete()}
 worker.onerror=e=>{if(job!==thisJob)return;job.status='error';job.error=e.message||'Il browser ha bloccato il processo locale.';end()};
 worker.onmessage=async({data:m})=>{
  if(job!==thisJob||job.status!=='running')return;
  if(m.error){job.status='error';job.error=m.error;end();return}
  if(m.row){job.rows.push(m.row);job.queued=m.queued;if(job.rows.length%10===1)render();return}
  job.summary=m;
  if(config.online){
   render();$('info').textContent+=' · Ricerca su Crossref…';
   try{thisJob.papers=await search(config.query)}catch{thisJob.searchError='Crossref non disponibile. Riprova in Fonti.'}
   if(job!==thisJob||job.status!=='running')return
  }
  job.status='done';end()
 };
 worker.postMessage({spaces:SPACES,config});
}
function resetResults(){
 selection=0;$('filter').value='all';$('papers').replaceChildren();$('searchState').textContent='';tab('tree');
}
$('go').onclick=async()=>{
 alertUser();
 try{
  const cfg=read();engine.compile(cfg);
  if(cfg.online&&!cfg.query)throw Error('Inserisci parole chiave o disattiva la ricerca online.');
  busy(true);resetResults();$('state').textContent='AVVIO…';const stamp=++epoch;
  if(remote){const answer=await api('start',cfg);await poll(answer.id,stamp)}
  else portable(cfg);
  if(innerWidth<851)document.querySelector('.results').scrollIntoView({block:'start'})
 }catch(e){busy(false);alertUser(e.message)}
};
$('stop').onclick=async()=>{
 if(!job)return;
 if(remote){try{await api('stop',{id:job.id})}catch(e){alertUser(e.message)}return}
 if(worker)worker.terminate();worker=null;job.status='stopped';persist();complete()
};
async function restore(j){
 if(active){$('history').close();alertUser('Hai già un processo attivo. Chiudi la cronologia per controllarlo.');return}
 loadConfig(j.config);resetResults();$('history').close();Network.view('lab');if(remote)await poll(j.id,++epoch);else{job=j;complete()}
}
$('historyBtn').onclick=async()=>{
 const box=$('jobs');box.replaceChildren();$('history').showModal();
 $('storage').textContent=remote?'Le ultime 100 ricerche in questo ambiente. Esporta prima di eliminare il Codespace.':'Fino a 12 ricerche nel browser, secondo lo spazio disponibile. Esporta il JSON per una copia permanente.';
 try{let js=remote?await api('history'):records();
  if(!js.length)add(box,'p','Nessun esperimento salvato.');
  for(const j of js)button(box,(j.config.name||'Esperimento')+' · '+new Date(j.created).toLocaleString('it-IT')+' · '+stages[j.status],()=>restore(j),'node')
 }catch(e){add(box,'p',e.message)}
};
$('download').onclick=()=>{
 const url=URL.createObjectURL(new Blob([JSON.stringify(job,null,2)],{type:'application/json'}));const a=document.createElement('a');
 a.href=url;a.download='MDA-'+job.id+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(url),2000)
};
$('upload').onchange=async e=>{
 try{
  const f=e.target.files[0];if(!f)return;if(f.size>8000000)throw Error('File oltre 8 MB.');
  const data=JSON.parse(await f.text());loadConfig(data.config);$('history').close();
  $('raw').open=true;$('source').focus();alertUser()
 }catch(err){$('history').close();alertUser('Importazione non riuscita. '+err.message)}
 finally{e.target.value=''}
};

async function verifyLean(box,data,source){
 if(!remote){add(box,'p','Modalità offline · verifica Lean disponibile nel server locale.','note');return}
 const out=add(box,'p','Controllo Lean in corso…','note');
 out.setAttribute('role','status');
 try{
  const result=await api('lean',data);
  const bytes=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(source));
  const hash=Array.from(new Uint8Array(bytes),b=>b.toString(16).padStart(2,'0')).join('');
  if(result.status==='verified'&&hash===result.sha256){
   out.textContent='Verificato da Lean · '+result.theorem+' · '+hash.slice(0,12);
   out.title=result.version+' · SHA-256 '+hash;
   out.className='badge';return
  }
  const why={timeout:'tempo esaurito',busy:'server occupato',unsupported:'certificato non generabile',
   unavailable:'Lean o Node assente',verified:'il sorgente non coincide',unverified:'controllo non concluso'};
  out.textContent='Non verificato · '+(why[result.status]||'esito assente')
 }catch{out.textContent='Non verificato · servizio locale non disponibile'}
}

function generalPanel(box,left,right){
 const d=add(box,'details');
 add(d,'summary','Prova generale in Lean · anche su spazi infiniti');
 d.ontoggle=()=>{
  if(!d.open||d.children.length>1)return;
  const source=MDAGeneral(engine,FORMAL,left,right);
  if(!source){add(d,'p','Nessun teorema associato.');return}
  add(d,'p','La prova usa gli assiomi di una topologia su un insieme arbitrario, anche vuoto. Lean controlla che i testi delle formule corrispondano alle voci del corpus.');
  add(d,'pre',source.slice(source.lastIndexOf('theorem selected')));
  verifyLean(d,{kind:'general',left,right},source);
  button(d,'Scarica la prova generale',()=>{
   const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([source],{type:'text/plain'}));
   a.download='GeneralProof.lean';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2500)
  })
 }
}

// Use the stored profile bit. Re-evaluating here could hide a disagreement.
function decisionPanel(box,row,run){
 const panel=add(box,'details');
 add(panel,'summary','Controlla la formula su un singolo spazio');
 panel.ontoggle=()=>{
  if(!panel.open||panel.children.length>1)return;
  const pool=engine.models.filter(m=>m.X.length<=run.summary?.modelSize);
  if(!pool.length||row.bits.length!==pool.length){
   add(panel,'p','Profilo incompatibile con il campione attuale. Ripeti la ricerca.');return
  }
  const lab=add(panel,'label','Spazio del campione');
  const select=add(lab,'select');select.id='decisionSpace';
  const display=add(panel,'div');display.id='decisionResult';
  display.setAttribute('aria-live','polite');
  const word=b=>b==='1'?'Vero':b==='0'?'Falso':'Indeterminato';
  pool.forEach((m,k)=>{
   const n=m.X.length;
   const name=n===0?'Spazio vuoto':n===1?'Un punto':n+' punti · '+(m.O.length===m.S.length?'discreto':m.O.length===2?'indiscreto':m.O.length+' aperti');
   add(select,'option',(k+1)+' · '+name+' · '+word(row.bits[k])).value=k
  });
  const first=row.bits.indexOf('0');
  select.value=String(first<0?0:first);
  select.onchange=()=>{
   display.replaceChildren();
   const k=Number(select.value),m=pool[k],bit=row.bits[k];
   add(display,'b','Risultato JavaScript · '+word(bit));
   const sets=m.O.map(a=>a?'{'+m.X.filter(i=>a&(1<<i)).join(', ')+'}':'∅');
   add(display,'p','Aperti dello spazio · '+sets.join('  '),'math');
   if(bit!=='0'&&bit!=='1'){
    add(display,'p','Nessun valore da certificare. La ricerca non ha completato questa valutazione.','note');return
   }
   const data={kind:'decision',index:engine.models.indexOf(m),n:m.X.length,opens:m.O.slice(),source:row.formula,value:bit==='1'};
   add(display,'p','Il controllo riguarda solo la formula e lo spazio selezionati. Un esito falso può essere certificato esattamente come uno vero.','note');
   const controls=add(display,'div','','chips');
   let source;
   try{source=MDALean(engine,MDACheck(engine)).decision(data)}
   catch(err){add(display,'p',err.message);return}
   if(remote){
    const check=button(controls,'Verifica con Lean',async()=>{
     check.disabled=true;
     const status=add(display,'div');
     await verifyLean(status,data,source);
     check.hidden=true
    },'primary')
   }else add(display,'p','Modalità offline · apri la prova con Lean 4.19.0 per verificarla.','note');
   button(controls,'Scarica la prova',()=>{
    const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([source],{type:'text/plain'}));
    a.download='Valutazione-'+(k+1)+'.lean';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2500)
   })
  };
  select.onchange()
 }
}
