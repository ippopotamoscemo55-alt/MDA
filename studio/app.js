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
const properties=[
 ['T₀',examples[1][1],'Kolmogorov'],
 ['T₁','(all x X (closed (sing x)))','T1'],
 ['Hausdorff',examples[0][1],'Hausdorff'],
 ['Regolare',examples[2][1],'regular'],
 ['Normale',examples[3][1],'normal'],
 ['Discreto','(all A S (open A))','discrete'],
 ['Indiscreto','(all U O (or (all x X (in x U)) (all x X (not (in x U)))))','indiscrete'],
 ['Connesso','(all U O (imp (closed U) (or (all x X (in x U)) (all x X (not (in x U))))))','connected'],
 ['T_D','(all x X (ex U O (ex F C (same (meet U F) (sing x)))))','TD locally closed singletons'],
 ['T₁⁄₂','(all x X (or (closed (sing x)) (open (sing x))))','T1/2 separation']
];
properties.push(
["R₀", "(all x X (all y X (imp (in x (cl (sing y))) (in y (cl (sing x))))))", "R₀"],
["R₁", "(all x X (all y X (imp (not (same (cl (sing x)) (cl (sing y)))) (ex U O (ex V O (and (in x U) (and (in y V) (disj U V))))))))", "R₁"],
["Urysohn", "(all x X (all y X (ex U O (ex V O (imp (not (eq x y)) (and (in x U) (and (in y V) (disj (cl U) (cl V)))))))))", "Urysohn"],
["Completamente normale senza T₁", "(all A S (all B S (imp (and (disj (cl A) B) (disj A (cl B))) (ex U O (ex V O (and (sub A U) (and (sub B V) (disj U V))))))))", "Completamente normale senza T₁"],
["Semiregolare", "(all x X (all U O (imp (in x U) (ex V O (and (in x V) (sub (int (cl V)) U))))))", "Semiregolare"],
["Estremamente sconnesso", "(all U O (open (cl U)))", "Estremamente sconnesso"],
["Topologia a partizione", "(all U O (closed U))", "Topologia a partizione"],
["Spazio porta", "(all A S (or (open A) (closed A)))", "Spazio porta"],
["Submassimale", "(all A S (imp (all x X (in x (cl A))) (open A)))", "Submassimale"],
["Risolvibile", "(ex A S (ex B S (and (disj A B) (and (all x X (in x (cl A))) (all y X (in y (cl B)))))))", "Risolvibile"],
["Ultraconnesso", "(all A C (all B C (imp (and (ex x X (in x A)) (ex y X (in y B))) (not (disj A B)))))", "Ultraconnesso"],
["Senza punti isolati", "(all x X (in x (cl (neg (sing x)))))", "Senza punti isolati"],
["Totalmente separato", "(all x X (all y X (imp (not (eq x y)) (ex U O (and (closed U) (and (in x U) (not (in y U))))))))", "Totalmente separato"],
["Totalmente sconnesso", "(all K S (imp (all A O (all B O (imp (and (sub K (join A B)) (disj K (meet A B))) (or (sub K A) (sub K B))))) (all x X (all y X (imp (and (in x K) (in y K)) (eq x y))))))", "Totalmente sconnesso"],
["Localmente connesso", "(all x X (all U O (imp (in x U) (ex V O (and (in x V) (and (sub V U) (all A O (all B O (imp (and (sub V (join A B)) (disj V (meet A B))) (or (sub V A) (sub V B)))))))))))", "Localmente connesso"],
["Sobrio", "(all F C (imp (and (ex z X (in z F)) (all A C (all B C (imp (same F (join A B)) (or (same F A) (same F B)))))) (ex x X (and (same F (cl (sing x))) (all y X (imp (same F (cl (sing y))) (eq x y)))))))", "Sobrio"],
["Monotonia della chiusura", "(all A S (all B S (imp (sub A B) (sub (cl A) (cl B)))))", "Monotonia della chiusura"],
["Estensività della chiusura", "(all A S (sub A (cl A)))", "Estensività della chiusura"],
["Additività della chiusura", "(all A S (all B S (same (cl (join A B)) (join (cl A) (cl B)))))", "Additività della chiusura"]
);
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
 $('prompt').textContent='Domanda impostata: controlla in Verifica la radice (#0) per l’implicazione diretta e i discendenti per le sue variazioni.';
 preview();
 return true;
}

$('compose').onclick=()=>{if(guided())$('parsed').scrollIntoView({block:'center'})};
$('direct').onclick=()=>{if(!active&&guided())$('go').click()};
function alertUser(m=''){$('alert').hidden=!m;$('alert').textContent=m;if(m)$('alert').scrollIntoView({block:'center'})}
function read(){
 const c={parentRef,anchor:document.body.dataset.ready?Network.anchor:null,version:'MDA/1'};
 for(const k of fields)c[k]=$(k).value.trim();
 for(const k of flags)c[k]=$(k).checked;
 for(const k of numbers)c[k]=Number($(k).value);
 return c;
}
function loadConfig(c){
 engine.compile(c);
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
 if(op==='all'||op==='ex')return (op==='all'?'∀':'∃')+x+'∈'+({X:'X',O:'τ',C:'C',S:'℘(X)'})[y]+' '+math(z);
 const sym={and:'∧',or:'∨',imp:'⇒',iff:'⇔',in:'∈',eq:'=',sub:'⊆',same:'=',meet:'∩',join:'∪'};
 if(op==='disj')return '('+math(x)+' ∩ '+math(y)+' = ∅)';
 if(sym[op])return '('+math(x)+' '+sym[op]+' '+math(y)+')';
 if(op==='sing')return '{'+math(x)+'}';
 return ({not:'¬',neg:'X ∖ ',open:'Aperto',closed:'Chiuso'}[op]||op)+'('+math(x)+')'
}
let viewLang='formal'; // 'formal' | 'human' | 'code'

function human(t){
 if(typeof t==='string')return t;
 const [op,x,y,z]=t;
 const dom={X:'punto',O:'aperto',C:'chiuso',S:'sottoinsieme'};
 if(op==='all')return 'per ogni '+dom[y]+' '+x+', '+human(z);
 if(op==='ex')return 'esiste un '+dom[y]+' '+x+' tale che '+human(z);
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
 if(document.body.dataset.ready)queueMicrotask(()=>Network.card());
 viewLang=$('notation').value;preview();if(job)render()
};
$('undoMove').onclick=()=>{
 const last=edits.pop();
 if(last && last.after===$('source').value)$('source').value=last.before;
 preview()
};
function editor({root,gens}){
 const initial=$('source').value;
 if(edits.at(-1)?.after!==initial)edits.length=0;
 $('undoMove').disabled=!edits.length;
 function visit(t,path){
  const [op,v,d,body]=typeof t==='string'?[t]:t;
  const quant=op==='all'||op==='ex';
  const label=quant?(op==='all'?'∀':'∃')+v+' ∈ '+d:op;
  const item=button($('branches'),label,()=>{
   const pane=$('choices');pane.replaceChildren();
   add(pane,'p',path.join('.')+' · '+formatFormula(t),'math');
   const seen=new Set([engine.print(root)]);
   function offer(name,next){
    const copy=structuredClone(root);
    let at=copy;
    for(const i of path.slice(1,-1))at=at[i];
    if(path.length>1)at[path.at(-1)]=next;
    const candidate=path.length===1?next:copy,source=engine.print(candidate);
    if(seen.has(source))return;
    try{engine.compile({...read(),source})}catch{return}
    seen.add(source);
    const line=add(pane,'details');
    add(line,'summary',name);add(line,'p',formatFormula(candidate),'math');
    button(line,'Applica',()=>{
     edits.push({before:initial,after:source});
     $('source').value=source;preview()
    });
   }
   if(quant){
    offer('Inverti quantificatore',[op==='all'?'ex':'all',v,d,body]);
    if(d!=='X')for(const k of ['S','O','C'])offer('Dominio '+k,[op,v,k,body]);
    if(['all','ex'].includes(body[0])&&body[0]!==op)
     offer('Scambia i quantificatori',[...body.slice(0,3),[op,v,d,body[3]]]);
   }else{
    for(const group of [['and','or','imp','iff'],['open','closed'],['same','sub','disj'],['meet','join'],['cl','int','neg']])
     if(group.includes(op))for(const k of group)offer('Sostituisci con '+k,[k,...t.slice(1)]);
    for(const k of ['cl','int','neg','not'])offer('Applica '+k,[k,t]);
    if(['not','cl','int','neg'].includes(op))offer('Rimuovi '+op,v);
   }
   if(seen.size===1)add(pane,'p','Nessuna mossa locale disponibile per questo termine.')
  });
  item.dataset.path=path.join(".");item.title=path.join('.')+' · '+engine.print(t);
  if(Array.isArray(t))for(let i=quant?3:1;i<t.length;i++)visit(t[i],[...path,i]);
 }
 visit(root,[0])
}

function preview(){
 $('branches').replaceChildren();$('choices').replaceChildren();
 try{const spec=engine.compile(read());$('parsed').textContent=formatFormula(spec.root);editor(spec)}
 catch(e){$('parsed').textContent=e.message}
}
function preset(){
 if(document.body.dataset.ready)Network.anchorTo(null);
 $('objective').open=false;
 const [name,source,rules,q,hint,grammar]=examples[+$('preset').value];
 $('grammar').value=grammar||'';$('name').value=name;$('source').value=source;$('rules').value=rules;$('goal').value='';
 $('lookup').value=$('query').value=q;$('prompt').textContent=hint;
 $('swap').checked=true;$('flip').checked=$('domains').checked=$('online').checked=false;
 parentRef=null;preview();
}
examples.forEach(([s],i)=>add($('preset'),'option',s).value=i);
$('preset').onchange=preset;$('preset').value='5';preset();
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
 for(const r of rs){
  if(filter==='different'&&!different(r)||filter==='unknown'&&!r.bits.includes('?')||filter==='profiles'&&r.group&&seen.has(r.group))continue;
  seen.add(r.group);
  let b=button(list,'',()=>{selection=r.id;tab('verify')},'node'+(different(r)?' hit':''));
  b.style.marginLeft=Math.min(r.depth,5)*5+'px';b.style.width='calc(100% - '+Math.min(r.depth,5)*5+'px)';
  add(b,'span','#'+r.id+' · '+r.move+' · livello '+r.depth,'note');
  add(b,'div',formatFormula(engine.parse(r.formula)),'math');
  add(b,'span',r.count+'/'+r.total+' veri · '+(r.group?'profilo '+r.group:'parziale')+(different(r)?' · testimone':''),'badge'+(different(r)?' warn':''));
 }
 if(!list.children.length)add(list,'p',rs.length?'Nessun nodo con questo filtro.':'In attesa del primo nodo…','note');
 list.scrollTop=scroll;
 if($('mapBox').open)drawMap(rs);
 if(!$('verify').hidden)inspect(selection)
}
$('filter').onchange=()=>{if(job)render()};
function inspect(id){
 const box=$('verify');box.replaceChildren();let r=job?.rows[id];
 if(!r){add(box,'p','Avvia un esperimento e seleziona un nodo.');return}
 add(box,'div','NODO #'+id+' · '+r.move+' · posizione '+r.path,'eyebrow');
 const path=add(box,'div','','path'),anc=[];
 for(let n=r;n;n=n.parent===null?null:job.rows[n.parent])anc.unshift(n);
 for(const n of anc)button(path,'#'+n.id+' '+n.move,()=>{selection=n.id;inspect(n.id)});
 add(box,'h3','Variante');add(box,'div',formatFormula(engine.parse(r.formula)),'math');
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
   add(block,'p','Su questo spazio la premessa è vera e la conclusione è falsa.','note');
  }else add(block,'p',v.status==='unknown'?'Indeterminata. Superato il limite di valutazione.':'Nessun controesempio tra gli spazi esaminati. Non è una prova generale.','note');
 }
 if(r.evidence&&Object.keys(r.evidence).length){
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
  loadConfig(job.config);$('source').value=r.pattern||r.formula;$('name').value='Ramo #'+r.id+' · '+job.config.name;
  parentRef=job.id+' / #'+r.id;
  if(document.body.dataset.ready)Network.anchorTo('L-'+job.id+'-'+r.id);preview(); 
  $('source').focus();$('source').scrollIntoView({block:'center'})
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
 $('papers').replaceChildren();$('searchState').textContent=items.length?items.length+' riferimenti da esaminare.':'Nessun riferimento restituito.';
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
 loadConfig(j.config);resetResults();$('history').close();if(remote)await poll(j.id,++epoch);else{job=j;complete()}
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
  $('source').focus();alertUser()
 }catch(err){$('history').close();alertUser('Importazione non riuscita. '+err.message)}
 finally{e.target.value=''}
};
