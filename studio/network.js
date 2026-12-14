"use strict";
const Network=(()=>{
const storeName='mda.rete.1',base=new Map(),index=new Map(),children=new Map(),out=new Map(),incoming=new Map(),runs=new Map();
const searchIndex=new Map(),links=new Map(),back=[],canonical=MDAResearch(engine,MDACheck(engine)).canonical;
const colors=['#24736e','#c47942','#576da7','#9062a1','#9d534f','#718345'];
const titles=['Strutture','Operatori','Separazione','Funzioni','Nucleo','Radici generate'];
let original,db,current='T2',wide=true,page=0,zoom=1,regPage=0,mode='nodes',anchor=null,pending=false,campaignWorker=null,cancelled=false;
const arr=(map,key)=>map.get(key)||[];
function append(map,key,value){if(!map.has(key))map.set(key,[]);map.get(key).push(value)}
function notify(text,bad=false){$('notice').hidden=!text;$('notice').textContent=text;$('notice').classList.toggle('bad',bad)}
// Concrete family sandbox. Enumerate subsets using the same model as the evaluator.
function familyLab(){
 const spaces=engine.models.filter(m=>m.X.length>0&&m.X.length<=3);
 const select=$('familySpace'),members=$('familySets'),result=$('familyResult');
 const set=(m,a)=>a?'{'+m.X.filter(i=>a&(1<<i)).join(', ')+'}':'∅';
 spaces.forEach((m,k)=>{
  const title=m.O.length===m.S.length?'discreta':m.O.length===2?'indiscreta':'modello '+(k+1);
  add(select,'option',m.X.length+' punti · '+title+' · '+m.O.length+' aperti').value=k;
 });
 select.value=spaces.findIndex(m=>m.X.length===3&&m.O.length===8);
 function render(f){
  const m=spaces[+select.value];
  $('familyOpens').textContent='Aperti di X  ·  '+m.O.map(a=>set(m,a)).join('  ');
  members.replaceChildren();
  const chosen=m.S.filter(a=>f&(1<<a));
  for(const a of m.S){
   const b=button(members,set(m,a),()=>{render(f^(1<<a));members.children[a].focus({preventScroll:true})});
   b.setAttribute('aria-pressed',String(chosen.includes(a)));
  }
  result.replaceChildren();
  const covered=m.unions[f],allOpen=chosen.every(a=>m.O.includes(a));
  const missing=m.X.find(i=>!chosen.includes(m.m[i]));
  const basis=allOpen&&missing===undefined;
  const labels=add(result,'div','','chips');
  add(labels,'b','⋃ B = '+set(m,covered));
  add(labels,'span',covered===m.full?'Ricoprimento':'Copertura incompleta',covered===m.full?'badge':'badge warn');
  add(labels,'span',basis?'Base':'Non è una base',basis?'badge':'badge warn');
  let why;
  if(!allOpen)why='Il membro '+set(m,chosen.find(a=>!m.O.includes(a)))+' non è aperto. Una base della topologia deve essere formata da aperti.';
  else if(covered!==m.full)why='Restano scoperti i punti di '+set(m,m.full^covered)+'.';
  else if(!basis)why='Il punto '+missing+' è coperto, ma il suo intorno aperto minimo '+set(m,m.m[missing])+' manca nella famiglia. Aggiungilo e osserva cosa cambia.';
  else why='La famiglia contiene l’intorno aperto minimo di ogni punto. Ogni aperto è quindi unione di membri della famiglia.';
  add(result,'p',why);
  const best=engine.minimumCover(m,f);
  if(best!==null){
   const keep=m.S.filter(a=>best&(1<<a));
   const drop=chosen.filter(a=>!keep.includes(a));
   add(result,'b','Numero minimo di insiemi per coprire X con membri di B · '+keep.length);
   if(drop.length){
    add(result,'p','Basta conservare '+keep.map(a=>set(m,a)).join(' e ')+'. Nessuna sottofamiglia più piccola copre X.');
    if(basis&&m.m.some(a=>!keep.includes(a)))add(result,'p','Con questa scelta perderai almeno un intorno aperto minimo. X resterà coperto, ma la sottofamiglia non sarà più una base.','note');
    button(result,'Riduci il ricoprimento',()=>{
     render(best);
     const undo=button(result,'Ripristina la famiglia',()=>{render(f);members.firstChild.focus()});
     undo.focus()
    })
   }else add(result,'p','La famiglia ha già cardinalità minima fra le sue sottofamiglie che coprono X.','note')
  }
  $('familyRepair').onclick=()=>render(m.m.reduce((a,b)=>a|(1<<b),0));
  $('familyReset').onclick=()=>render(1<<m.full)
 }
 select.onchange=()=>render(1<<spaces[+select.value].full);
 select.onchange()
}
familyLab();

const areas=[...new Set(FORMAL.corpus.map(x=>x.area))];
for(const name of areas)add($('area'),'option',name).value=name;
function library(){
 const list=$('entries'),q=$('term').value.trim().toLowerCase();
 list.replaceChildren();
 const filtered=FORMAL.corpus.filter(v=>(!$('area').value||v.area===$('area').value)&&
  [v.name,v.note,v.id,v.query,v.formula].join(' ').toLowerCase().includes(q));
 $('numEntries').textContent=filtered.length+' di '+FORMAL.corpus.length+' voci';
 for(const v of filtered){
  const card=add(list,'article','','panel');
  add(card,'div',v.area+' · '+v.id,'eyebrow');add(card,'h2',v.name);
  add(card,'p',v.note);
  const controls=add(card,'div','','chips');
  button(controls,'Confronta',()=>{guide.compare(v.id);view('start')},'primary');
  button(controls,'Esplora',()=>{
   if(active||pending){notify('Attendi la conclusione della ricerca.',true);return}
   const root=engine.validate(engine.parse(v.formula));
   loadConfig({name:v.name,source:v.formula,goal:'',grammar:'',...guidedPlan(root),
    structural:true,depth:2,max:30,size:v.area==='Famiglie'?3:4,query:v.query,anchor:base.has(v.id)?v.id:null});
   $('objective').open=false;$('raw').open=false;$('prompt').textContent=v.note;view('lab')
  },'editEntry');
  button(controls,'Usa come obiettivo',()=>{
   if(active||pending)return;
   $('goal').value=v.formula;$('objective').open=true;preview();view('lab');
   $('objective').scrollIntoView({block:'center'})
  });
  if(['OPEN_UNION','COVER_DEF','BASE_CRITERION'].includes(v.id))
   generalPanel(card,v.formula,v.formula);
  const detail=add(card,'details');
  add(detail,'summary','Formula ed esempi');
  detail.ontoggle=()=>{
   if(!detail.open||detail.children.length>1)return;
   const tree=engine.validate(engine.parse(v.formula));
   add(detail,'p',v.kind,'note');add(detail,'p',formatFormula(tree),'math');
   add(detail,'pre',v.formula);
   if(v.formula.includes('@'))add(detail,'pre',engine.print(tree));
   add(detail,'p',v.review,'note');
   const sample=engine.models.filter(m=>m.X.length>0&&m.X.length<=3);
   for(const flag of [true,false]){
    let partial=false;
    const m=sample.find(m=>{
     try{return engine.decide(tree,m,{left:3000000})===flag}
     catch{partial=true;return false}
    });
    add(detail,'b',flag?'Esempio':'Controesempio');
    if(!m){add(detail,'p',partial?'Campione incompleto.':'Nessuno fra i modelli da 1 a 3 punti.','note');continue}
    const opens=m.O.map(o=>m.X.filter(i=>o&(1<<i)));
    add(detail,'p','Aperti '+opens.map(u=>u.length?'{'+u.join(', ')+'}':'∅').join(', '),'math');
    witnessView(detail,{n:m.X.length,opens})
   }
  };
 }
}

$('term').oninput=library;$('area').onchange=library;
let guide;
function view(name){
 $('moreTools').open=false;
 if(name==='start')guide?.refresh();
 document.body.dataset.screen=name;
 if(name==='library')library();
 for(const el of document.querySelectorAll('[data-section]')){
  el.setAttribute('aria-current',el.dataset.section===name?'page':'false');el.classList.toggle('here',el.dataset.section===name);$(el.dataset.section).hidden=el.dataset.section!==name
 }
 if(name==='atlas')paint();
 if(name==='register')register();
 if(name==='campaign')frontier();
 window.scrollTo(0,0)
}
const trim=(v,n=95)=>String(v||'').length>n?String(v).slice(0,n-1)+'…':String(v||'');
const describe=n=>n.titolo||n.id;
const state=n=>[n.livello,n.esito,n.stato].filter(Boolean).join(' · ');
const roots=()=>[...base.values()].filter(n=>n.livello==='radice');
const runId=(j,i)=>'L-'+j.id+'-'+i;
const isEdited=n=>n?.local;
function color(n){
 if(!n)return '#a3a8a4';
 if(n.local)return n.row.conflict?'#bf4436':different(n.row)?'#bf743f':'#267872';
 return colors[Number(base.get(n.radice)?.extra?.zona?.slice(1))-1]||'#607b74'
}

const formula=(k)=>properties[k][1];
const t2=formula(2),pair=(a,b)=>'(and '+a+' '+b+')';
const mappings={
 BASE:[FORMAL.corpus.find(v=>v.id==='BASE_CRITERION').formula,'topological base local characterization','','Criterio locale per una base'],
 TOP:[FORMAL.corpus.find(v=>v.id==='OPEN_UNION').formula,'topology open sets union','','Assioma di unione degli aperti'],
 INTO:[FORMAL.corpus.find(v=>v.id==='NBD').formula,'neighbourhood topology','interno: (int $a) => (cl $a)','Intorno e interno'],
 T0:[formula(0),'Kolmogorov separation axioms',examples[1][2]],
 T1:[formula(1),'T1 separation topology','aperto: (closed $a) => (open $a)'],
 T2:[t2,'Hausdorff separation axioms topology',startRules],
 T3:[pair(formula(1),formula(3)),'regular T3 topology',startRules],
 T4:[pair(formula(1),formula(4)),'normal T4 topology',startRules],
 CONN:[formula(7),'connected topological spaces','duale: (closed $a) => (open $a)'],
 CHIU:[examples[4][1],examples[4][3],examples[4][2],'Idempotenza della chiusura'],
 INT:['(all A S (same (int (int A)) (int A)))','interior topology','chiudi: (int $a) => (cl $a)','Idempotenza dell’interno'],
 DENS:['(all A S (iff (all x X (in x (cl A))) (all U O (imp (ex y X (in y U)) (not (disj U A))))))','dense subsets topology',startRules,'Due caratterizzazioni della densità'],
 FRON:['(all A S (same (meet (cl A) (neg (int A))) (meet (cl A) (cl (neg A)))))','boundary topological space','duale: (cl $a) => (int $a)','Due formule per la frontiera'],
 ISOL:['(all x X (iff (open (sing x)) (ex U O (same U (sing x)))))','isolated points topology','chiuso: (open $a) => (closed $a)','Caratterizzazione dei punti isolati'],
 DER:['(all A S (all x X (iff (in x (cl (meet A (neg (sing x))))) (all U O (imp (in x U) (not (disj U (meet A (neg (sing x))))))))) )','derived set limit point topology',startRules,'Caratterizzazione dei punti di accumulazione'],
 'T2-M2':[t2.replace('(disj U V)','(disj (cl U) (cl V))'),'Urysohn separation axiom',startRules],
 'T2-M3':['(all U O (all V O (imp (and (ex x X (in x U)) (ex y X (in y V))) (not (disj U V)))))','hyperconnected topological space',startRules],
 'T2-M5':[t2.replaceAll(' U O',' U C').replaceAll(' V O',' V C'),'closed sets separation T1',startRules],
 'T2-M8':[t2.replace('(all y X\n  (ex U O','(ex U O\n  (all y X'),'uniform separation topology',startRules],
 'CHIU-M7-V20':['(all A S (all x X (iff (in x (cl A)) (ex y X (and (in y A) (in x (cl (sing y))))))))','Alexandrov closure singletons','duale: (cl $a) => (int $a)','Identità da verificare sui modelli finiti'],
 'CHIU-M8-V20':['(all A S (all x X (iff (in x (cl A)) (ex y X (and (in y A) (in x (cl (sing y))))))))','Alexandrov point closure','duale: (cl $a) => (int $a)','Confronto fra chiusura e chiusure puntuali']
};
function configFor(n){
 if(n.local){
  const job=runs.get(n.jobId);
  return continuation(job.config,n.row,n.id,trim(n.titolo,60))
 }
 const m=mappings[n.id];
 return {name:trim(m?.[3]||describe(n),65),source:m?.[0]||'',rules:m?.[2]||'',grammar:'',query:m?.[1]||'',goal:'',
  depth:3,max:30,size:['BASE','TOP'].includes(n.id)?3:4,swap:true,domains:false,flip:false,online:false,anchor:n.id,version:'MDA/1'}
}
function anchorTo(id){
 anchor=index.has(id)?id:null;$('anchorBox').hidden=!anchor;$('anchorBox').replaceChildren();
 if(anchor){
  add($('anchorBox'),'span','Origine · '+id+' · '+trim(describe(index.get(id)),65));
  button($('anchorBox'),'Scollega',()=>anchorTo(null),'link');
 }
}
function explore(n){
 if(active||pending){notify('Attendi la fine del ciclo o fermalo.',true);return}
 const c=configFor(n);
 if(c.source)loadConfig(c);else{$('preset').value=examples.length-1;preset();$('name').value=c.name}
 anchorTo(n.id);$('prompt').textContent=c.source?'Controlla la formalizzazione proposta e scegli le trasformazioni da mettere alla prova.':'Questo nodo non ha ancora una traduzione MDA/1. Inserisci una formula oppure usa la composizione guidata.';
 $('objective').open=!!c.goal;view('lab');preview();
 if(!c.source)notify('Hai selezionato un nodo testuale. Il collegamento registra la provenienza, non una traduzione automatica del testo.')
}
function addNode(n){
 index.set(n.id,n);
 if(n.genitore)append(children,n.genitore,n.id);
 searchIndex.set(n.id,[n.id,n.titolo,n.dopo,n.cambio,n.motivo,n.autore,n.letteratura,n.definizione,n.row?.formula].join(' ').toLowerCase())
}
function bridge(a,b){append(out,a,b);append(incoming,b,a)}
function rebuild(){
 for(const map of [index,children,out,incoming,searchIndex,links])map.clear();
 for(const n of base.values())addNode(n);
 for(const [a,b] of original.bridges)bridge(a,b);
 const exact=new Map();
 for(const [id,m] of Object.entries(mappings))if(base.has(id))append(exact,canonical(m[0]),id);
 for(const j of runs.values()){
  const parent=j.config.anchor;
  const root=base.get(parent)?.radice||index.get(parent)?.radice||'MIE';
  for(const r of j.rows){
   const id=runId(j,r.id);
   const from=r.parent===null?parent:runId(j,r.parent);
   const proof=Object.values(r.evidence||{});
   const esito=r.conflict?'conflitto':proof.some(v=>v.status==='confirmed')?'testimone ricontrollato':
    different(r)?'testimone da rivedere':!r.group?'incompleta':proof.some(v=>v.status==='tautology')?'deduzione logica':'campione finito';
   addNode({id,genitore:from,radice:root,livello:r.parent===null?'esperimento':'derivazione',stato:'bozza locale',esito,
    titolo:r.parent===null?j.config.name||'Ricerca personale':r.move+' · #'+r.id,jobId:j.id,local:true,row:r,autore:'MDA/1'});
   const sig=canonical(r.formula),same=arr(exact,sig);
   for(const to of same.slice(0,4))if(to!==from&&index.get(to)?.jobId!==j.id){append(links,id,to);append(links,to,id)}
   if(same.length<4)append(exact,sig,id)
  }
  if(Array.isArray(j.config.repair?.topics))for(const topic of j.config.repair.topics)if(base.has(topic))bridge(runId(j,0),topic);
  if(j.config.repair?.topic&&base.has(j.config.repair.topic))bridge(runId(j,0),j.config.repair.topic);
  for(const [a,b] of j.summary?.edges||[])if(j.rows[a]&&j.rows[b]&&j.rows[b].parent!==a&&a!==b)bridge(runId(j,a),runId(j,b));
 }
}
function openDB(){
 return new Promise((ok,no)=>{
  const req=indexedDB.open(storeName,2);
  req.onupgradeneeded=()=>{
   if(!req.result.objectStoreNames.contains('runs'))req.result.createObjectStore('runs',{keyPath:'id'});
   req.result.createObjectStore('plans')
  };
  req.onblocked=()=>notify('Chiudi le altre schede di MDA per aggiornare l’archivio.',true);
  req.onerror=()=>no(req.error);req.onsuccess=()=>{req.result.onversionchange=()=>req.result.close();ok(req.result)}
 })
}
function access(write,values=[]){
 return new Promise((ok,no)=>{
  const tr=db.transaction('runs',write?'readwrite':'readonly'),table=tr.objectStore('runs');
  let result;
  if(write)for(const j of values)table.put(j);
  else result=table.getAll();
  tr.oncomplete=()=>ok(result?.result);tr.onabort=()=>no(tr.error);
 })
}
async function remember(batch,committed=false){
 if(!batch.length)return;
 let persisted=false;
 try{if(db){if(!committed)await access(true,batch);persisted=true}}catch{}
 for(const j of batch)runs.set(j.id,j);
 rebuild();stats();
 if(!persisted)notify('Salvataggio del browser non disponibile. Esporta l’archivio prima di chiudere.',true)
 else notify('Rete aggiornata · '+batch.reduce((a,j)=>a+j.rows.length,0)+' nodi di lavoro. Esporta una copia per conservarli anche fuori dal browser.');
 if(!$('atlas').hidden)paint();
 if(!$('campaign').hidden)frontier();
 if(!$('register').hidden)register()
}
async function record(job){
 if(!job||runs.has(job.id)||!job.rows.length||!job.summary?.verifierVersion||job.status!=='done')return;
 if(job.config.anchor&&!index.has(job.config.anchor))job={...job,config:{...job.config,anchor:null}};
 await remember([structuredClone(job)]);
}
function openNode(id,overview=false,track=true){
 if(!index.has(id)){notify('Collegamento senza nodo di destinazione: '+id,true);return}
 if(track)back.push([current,wide,page]);
 current=id;wide=overview;page=0;zoom=1;view('atlas')
}
function stats(){
 const s=$('netStats');s.replaceChildren();
 const items=[['definizioni iniziali',roots().length,'radice'],['schede originali',base.size,''],['ponti',original.bridges.length,''],['aperte',[...base.values()].filter(n=>n.esito==='aperta').length,'aperta'],['nuove schede',index.size-base.size,'local']];
 for(const [label,num,k] of items){
  const el=button(s,'',()=>{if(k==='radice')openNode(index.get(current)?.radice==='MIE'?'T2':index.get(current).radice,true);else if(k==='local')view('campaign');else {resetFilters();$('rOutcome').value=k;view('register')}});
  add(el,'b',String(num));el.append(label)
 }
}
function line(parent,n,extra=''){
 const e=button(parent,'',()=>openNode(n.id),'resultLine');
 add(e,'small',n.id+' · '+(extra||n.esito||n.livello));add(e,'span',trim(describe(n),130));return e
}
function linked(box,title,ids,expanded=false){
 const unique=[...new Set(ids)];if(!unique.length)return;
 const d=add(box,'details');d.open=expanded;add(d,'summary',title+' · '+unique.length);
 let offset=0;
 function next(){
  const group=unique.slice(offset,offset+25);
  for(const id of group){
   const n=index.get(id);if(n)line(d,n);else add(d,'p',id+' · destinazione assente','note')
  }
  offset+=group.length;
  if(offset<unique.length){const b=button(d,'Altri nodi',()=>{b.remove();next()})}
 }
 next()
}
const theorems=[
 ['T2','hausdorff_t1','Hausdorff ⇒ T₁','Due aperti disgiunti separano punti distinti. Il complementare di un singoletto è unione di aperti.'],
 ['T2-M8','fixedLeft_iff_discrete','Aperto sinistro fissato ⇔ discrezione','La formula sceglie U dopo x e prima di y. Per ogni coppia distinta richiede x ∈ U, y ∈ V e disgiunzione. È certificata la caratterizzazione globale.'],
 ['T0','oneEarly_iff_TD','Un aperto anticipato ⇔ T_D','La distinzione richiede y ∉ U oppure x ∉ V. Scegliendo U prima di y si caratterizzano i singoletti localmente chiusi.'],
 ['T0','bothEarly_iff_THalf','Entrambi gli aperti anticipati ⇔ T₁⁄₂','Scegliendo entrambi gli aperti prima di y si caratterizzano i singoletti aperti oppure chiusi.']
];
function downloadLean(name,src){
 const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([src],{type:'text/plain;charset=utf-8'}));
 a.download=name+'.lean';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2500)
}
function formalCards(el,id){
 const selected=theorems.filter(([k])=>!id||id===k);
 if(!selected.length)return;
 const d=add(el,'details');d.open=!id;
 add(d,'summary','Dimostrazioni Lean · '+selected.length);
 add(d,'p','Verificate in fase di sviluppo con Lean 4.19.0, su spazi definiti tramite predicati. La certificazione si riferisce ai soli enunciati indicati.','note');
 for(const [key,name,title,desc] of selected){
  const block=add(d,'div','','passage');add(block,'b',title);
  add(block,'p',desc);add(block,'code','MDA.'+name);
  if(!id)button(block,'Apri '+key,()=>openNode(key),'link')
 }
 button(d,'Scarica Separation.lean',()=>downloadLean('Separation',FORMAL.Separation));
 const code=add(d,'details');add(code,'summary','Mostra il sorgente completo');add(code,'pre',FORMAL.Separation);
 if(!id){
  add(d,'p','Campagna di riferimento · 66 esportazioni, '+FORMAL.hashes.length+' sorgenti distinti compilati con Lean 4.19.0. Un controllo volutamente falso è stato respinto. L’app confronta impronte SHA-256, non esegue Lean nel browser.');
  add(d,'p','Il certificato seguente verifica su due punti la validità della topologia, la verità di T₀ e la falsità di T₁. La corrispondenza fra il linguaggio MDA/1 e Lean è testata, non formalizzata.');
  button(d,'Scarica Sierpinski.lean',()=>downloadLean('Sierpinski',FORMAL.Sierpinski))
 }
}
function nextConfig(j,s){
 const r=j.rows[s.id];
 return {...j.config,manual:undefined,source:'(and '+r.formula+' '+s.h+')',goal:j.summary.goalFormula,
  name:'M9 · '+s.title+' + #'+r.id,anchor:runId(j,r.id),parentRef:j.id+' / #'+r.id,grammar:'',rules:'',swap:true,
  flip:false,domains:false,online:false,max:10,depth:1,repair:{topics:s.anchors,topic:s.anchor,hypothesis:s.title,kept:s.keep}}
}
function proofPanel(box,r,j){
 const goal=j?.summary?.goalFormula;
 if(goal&&!r.conflict){
  for(const [left,right,label] of [[r.formula,goal,'Variante ⇒ obiettivo'],[goal,r.formula,'Obiettivo ⇒ variante']]){
   const result=MDACofinite(engine).separate(left,right);
   if(result){add(box,'b',label+' · falsa su ℕ');infiniteCard(box,result)}
  }
 }
 for(const [key,label] of [['forward','Variante ⇒ obiettivo'],['back','Obiettivo ⇒ variante']]){
  const v=r[key],e=r.evidence?.[key],a=add(box,'div','','passage');add(a,'b',label);
  if(v.witness){
   const w=v.witness;
   add(a,'p',e?.status==='confirmed'?'Controesempio confermato dal calcolo con insiemi.':e?.status==='disagreement'?'Disaccordo fra i due motori.':e?.reason||'Testimone da rivedere.');
   add(a,'div',w.n+' punti · aperti '+w.opens.map(x=>x.length?'{'+x.join(', ')+'}':'∅').join(', '),'math')
   if(e?.status==='confirmed'&&j?.summary?.goalFormula)showFailure(a,w,key==='forward'?j.summary.goalFormula:r.formula);
   witnessView(a,w);
   if(e?.status==='confirmed'&&j?.summary?.goalFormula){
    const args=key==='forward'?[r.formula,j.summary.goalFormula]:[j.summary.goalFormula,r.formula];
    if(crypto.subtle){
     const label=add(a,'p','Controllo dell’impronta del certificato…','note');
     try{
      const source=MDALean(engine,MDACheck(engine)).certificate(...args,w);
      verifyLean(a,{kind:'finite',left:args[0],right:args[1],witness:w},source);
      const data=new TextEncoder().encode(source);
      crypto.subtle.digest('SHA-256',data).then(bytes=>{
       const hex=Array.from(new Uint8Array(bytes),b=>b.toString(16).padStart(2,'0')).join('');
       label.textContent=FORMAL.hashes.includes(hex)?'Questo sorgente coincide con un certificato compilato da Lean 4.19.0 nella campagna di riferimento.':'Certificato generato per questa coppia di formule.';
       label.title=hex
      }).catch(()=>label.textContent='Impronta non disponibile.')
     }catch{label.textContent='Certificato non disponibile.'}
    }else add(a,'p','Compila il certificato in Lean per controllarlo.','note');
    const transfer=add(a,'details');
    add(transfer,'summary','Perché questo esempio confuta la regola generale');
    transfer.ontoggle=()=>{
     if(!transfer.open||transfer.children.length>1)return;
     add(transfer,'p','Lean costruisce uno spazio topologico a partire dagli aperti del testimone. Su questo spazio la premessa vale e la conclusione fallisce. Basta un solo caso per confutare l’implicazione universale.');
     try{
      const proof=MDALean(engine,MDACheck(engine)).transfer(...args,w);
      verifyLean(transfer,{kind:'transfer',left:args[0],right:args[1],witness:w},proof);
      button(transfer,'Scarica la confutazione completa',()=>downloadLean('Refutation',proof))
     }catch(err){add(transfer,'p',err.message,'note')}
    };
    button(a,'Esporta certificato Lean',()=>{
     const [left,right]=key==='forward'?[r.formula,j.summary.goalFormula]:[j.summary.goalFormula,r.formula];
     try{downloadLean('MDA-'+j.id+'-'+r.id+'-'+key,MDALean(engine,MDACheck(engine)).certificate(left,right,w))}
     catch(err){add(a,'p',err.message,'note')}
    });

   }
  }else if(e?.status==='tautology'){
   add(a,'p','Tautologia proposizionale su '+e.atoms.length+' atomi · '+e.cases+' valutazioni. Le parti quantificate sono trattate come atomi.');
   add(a,'pre',e.atoms.join('\n'));
   if(goal){
    const [left,right]=key==='forward'?[r.formula,goal]:[goal,r.formula];
    const source=MDALogic(engine,MDACheck(engine),left,right);
    if(source){
     add(a,'p','La prova considera tutte le assegnazioni di verità, anche per proprietà di spazi infiniti. Non usa gli assiomi della topologia.','note');
     verifyLean(a,{kind:'logic',left,right},source);
     button(a,'Esporta prova logica',()=>downloadLean('LogicalImplication',source))
    }
   }
  }else add(a,'p',v.status==='unknown'?'Esame parziale.':'Nessun controesempio sul campione finito. Non prova il caso generale.','note')
 }
 for(const s of (j?.summary?.suggestions||[]).filter(s=>s.id===r.id)){
  const a=add(box,'div','','passage');
  if(s.minimalOnSample)add(a,'p','Ciascuna ipotesi presa da sola lascia almeno un controesempio nel campione.','note');
  add(a,'b','Prova ad aggiungere '+s.title);
  add(a,'p','Ipotesi suggerita dal campione. Elimina i controesempi osservati e conserva '+s.keep+' modelli positivi. Da verificare fuori campione.');
  button(a,'Prova questa ipotesi',()=>{try{loadConfig(nextConfig(j,s));$('objective').open=true;view('lab')}catch(e){notify(e.message,true)}})
 }
}
function card(){
 const n=index.get(current),box=$('card');box.replaceChildren();
 if(n.genitore&&index.has(n.genitore)){
  const prev=index.get(n.genitore);
  button(box,'← Da '+trim(describe(prev),40),()=>openNode(prev.id),'link');
 }
 add(box,'div',n.local?(n.row.parent===null?'INIZIO DELLA RICERCA':'MODIFICA '+n.row.depth):n.id+' · '+n.livello,'eyebrow');add(box,'h2',describe(n));
 for(const k of ['esito','stato','autore'])if(n[k])add(box,'span',n[k],'badge');
 const actions=add(box,'div','','actions');
 if(n.livello==='radice'&&wide)button(actions,'Apri i rami',()=>openNode(n.id));
 button(actions,n.local?'Continua da qui':mappings[n.id]?'Esplora la formula':'Collega una formula',()=>explore(n),'primary');
 if(n.local){
  const j=runs.get(n.jobId),r=n.row;
  if(r.parent!==null&&j.rows[r.parent]){
   add(box,'p','Prima della modifica','note');
   add(box,'p',formatFormula(engine.parse(j.rows[r.parent].formula)),'math');
   add(box,'p','Dopo la modifica','note')
  }
  add(box,'p',formatFormula(engine.parse(r.formula)),'math');
  if(r.transformation)explain(box,r.transformation);
  add(box,'p','Obiettivo · '+formatFormula(engine.parse(j.summary.goalFormula)),'note');
  add(box,'p',r.count+' modelli positivi su '+r.total+' · livello '+r.depth+' · priorità '+r.priority,'note');
  if(r.id===0&&j.config.repair)add(box,'p','Ponte tematico · '+j.config.repair.hypothesis+'. La radice collegata può richiedere assiomi aggiuntivi.','note');
  proofPanel(box,r,j);
  const d=add(box,'details');add(d,'summary','Formula, trasformazione e parametri');
  add(d,'pre',r.pattern+'\n'+r.move+' @ '+r.path+'\n'+JSON.stringify(j.config,null,2));
  if(j.papers?.length){const papers=add(box,'details');add(papers,'summary','Metadati della ricerca · da leggere');for(const p of j.papers)add(papers,'p',[p.title?.[0],p.DOI].join(' · '))}
 }else{
  if(n.dopo)add(box,'p',n.dopo);
  formalCards(box,n.id);
  if(mappings[n.id]){
   const d=add(box,'details');add(d,'summary',mappings[n.id][3]||'Formalizzazione proposta · MDA/1');add(d,'div',formatFormula(engine.parse(mappings[n.id][0])),'math')
  }
  for(const [k,l] of Object.entries({cambio:'Ingrediente modificato',variante:'Variante',definizione:'Definizione',motivo:'Argomento',prova:'Tipo di prova',letteratura:'Letteratura',prossima:'Prossimo passo'}))
   if(n[k]){const d=add(box,'details');add(d,'summary',l);add(d,'p',n[k])}
  const edits=original.changes.filter(x=>x.node_id===n.id);
  if(edits.length){const d=add(box,'details');add(d,'summary','Revisioni · '+edits.length);
   for(const e of edits){add(d,'b',[e.autore,e.old_stato+' → '+e.new_stato].join(' · '));add(d,'p',e.nota||e.source)}}
 }
 linked(box,'Varianti ottenute da qui',arr(children,n.id),true);
 linked(box,'Collegamenti verso altre schede',arr(out,n.id));linked(box,'Schede che rimandano qui',arr(incoming,n.id));
 linked(box,'Stessa formula a rinomina delle variabili',arr(links,n.id));
 if(n.ritorno)linked(box,'Ritorno',[n.ritorno])
}
function paint(){
 const n=index.get(current),trail=$('trail');trail.replaceChildren();
 const parents=[];let p=n;
 while(p&&parents.length<48){parents.unshift(p);p=index.get(p.genitore)}
 for(const [i,a] of parents.entries()){
  if(i)add(trail,'span','→');
  const step=button(trail,trim(describe(a),32),()=>openNode(a.id));
  step.title=a.id;
  if(a.id===current)step.setAttribute('aria-current','step')
 }
 $('previous').disabled=back.length===0;
 const svg=$('map');svg.replaceChildren();
 const mk=(tag,attrs={},parent=svg,txt='')=>{
  let el=document.createElementNS(svg.namespaceURI,tag);
  for(const [k,v] of Object.entries(attrs))el.setAttribute(k,v);
  el.textContent=txt;parent.append(el);return el
 };
 const centered=(x,y,t,size,fill,parent,weight=500)=>mk('text',{x,y,fill,'font-size':size,'font-weight':weight,'text-anchor':'middle'},parent,t);
 const child=arr(children,n.id),near=[...new Set([...child,...arr(out,n.id),...arr(incoming,n.id),...arr(links,n.id)])].filter(k=>index.has(k)&&k!==n.id);
 const list=wide?roots():near.slice(page*14,page*14+14).map(id=>index.get(id));
 const positions=new Map(),l=list.length;
 const pos=(a,r)=>[340+Math.sin(a)*r,300-Math.cos(a)*r];
 const point=(x,y)=>x+','+y;
 const viewWidth=Math.min(300,Math.max(100,zoom*100));
 svg.style.width=viewWidth+'%';
 if(wide){
  for(const r of [90,160,230])mk('circle',{cx:340,cy:300,r,fill:'none',stroke:'#d7dfd9','stroke-dasharray':'3 6'});
  for(let i=0;i<l;i++){
   const a=i*2*Math.PI/l;positions.set(list[i].id,pos(a,228));
   mk('path',{d:'M'+point(...pos(a-.065,242))+' A242,242 0 0 1 '+point(...pos(a+.065,242)),fill:'none',stroke:color(list[i]),'stroke-width':3})
  }
  const lines=new Map();
  for(const [a,b] of original.bridges){
   const u=base.get(a)?.radice,v=base.get(b)?.radice;
   if(!u||!v||u===v)continue;
   const key=[u,v].sort().join(':');lines.set(key,(lines.get(key)||0)+1)
  }
  if($('bridges').checked){
   for(const [key,num] of [...lines].sort((a,b)=>a[0].includes(n.radice)-b[0].includes(n.radice))){
    const [u,v]=key.split(':'),a=positions.get(u),b=positions.get(v);if(!a||!b)continue;
    const hot=u===n.radice||v===n.radice;
    const edge=mk('path',{d:'M'+point(...a)+' Q340,300 '+point(...b),fill:'none',stroke:hot?color(n):'#55867f','stroke-opacity':hot?.66:.09,'stroke-width':hot?1.5+Math.log2(num):.5+Math.log2(num)*.26});
    mk('title',{},edge,u+' ↔ '+v+' · '+num+' ponti')
   }
  }
 }else{
  list.forEach((v,i)=>{
   const a=2*Math.PI*i/l,[x,y]=pos(a,207);positions.set(v.id,[x,y]);
   const direct=child.includes(v.id);
   mk('line',{x1:340,y1:300,x2:x,y2:y,stroke:direct?color(v):'#ba865b','stroke-width':2,'stroke-dasharray':direct?'':'6 5',opacity:.68})
  });
 }
 for(let i=0;i<l;i++){
  const v=list[i],a=2*Math.PI*i/l,[x,y]=positions.get(v.id),f=color(v);
  const g=mk('g',{role:'button',tabindex:0,'aria-label':v.id+' '+describe(v)});
  const select=()=>{openNode(v.id,wide&&v.id!==current);if(innerWidth<851)$('card').scrollIntoView({block:'start'})};
  g.onclick=select;g.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();select()}};
  mk('title',{},g,v.id+' · '+describe(v));
  if(wide){
   const hot=v.id===n.radice;
   mk('circle',{cx:x,cy:y,r:17,fill:'transparent'},g);
   mk('circle',{cx:x,cy:y,r:hot?12:5+Math.min(5,arr(children,v.id).length/4),fill:f,stroke:'#fff','stroke-width':2,class:'ring'},g);
   const [tx,ty]=pos(a,i%2?282:264);
   centered(tx,ty+5,v.id,hot?17:13,hot?f:'#253c39',g,hot?800:650)
  }else{
   const direct=child.includes(v.id);
   mk('rect',{x:x-45,y:y-20,width:90,height:40,rx:11,fill:direct?'#f4faf3':'#fcf1e4',stroke:f,class:'ring'},g);
   centered(x,y-2,v.local?'#'+v.row.id:trim(v.id.split('-').slice(-2).join('-'),11),12,f,g,700);
   centered(x,y+13,trim(v.titolo,12),11,'#3f504e',g)
  }
 }
 const center=mk('g',{role:'button',tabindex:0,'aria-label':wide?'Apri rami di '+n.id:'Sali al genitore'});
 center.onclick=()=>openNode(wide?current:n.genitore||n.radice||'T2',!wide&&!n.genitore&&base.has(n.radice));
 if(!wide&&!n.genitore&&!base.has(n.radice))center.onclick=()=>view('campaign');
 center.onkeydown=e=>{if(e.key==='Enter')center.onclick()};
 mk('circle',{cx:340,cy:300,r:94,fill:'#143d38',stroke:'#fffcf2','stroke-width':5,class:'ring'},center);
 centered(340,271,wide?'PARTENZA':n.livello.toUpperCase(),12,'#bedacb',center,700);
 centered(340,305,trim(n.local?'#'+n.row.id:n.id,15),n.id.length>9?16:27,'#fffdf3',center,600);
 centered(340,330,wide?child.length+' rami  →':n.genitore?'↑  Precedente':'↑  Panoramica',14,'#d4efaf',center);
 const legend=$('legend');legend.replaceChildren();
 (wide?titles:['Varianti dirette','Ponti e corrispondenze']).forEach((label,i)=>add(legend,'span',label).style.setProperty('--dot',wide?colors[i]:['#267872','#ba865b'][i]));
 $('bridges').parentElement.hidden=!wide;
 const pg=$('pagination');pg.replaceChildren();
 if(!wide&&near.length>14)pages(pg,page,near.length,14,v=>{page=v;paint()});
 if(!wide&&!near.length)add(pg,'p','Questo nodo non ha ancora discendenti o ponti.','note');
 card()
}
function pages(box,i,n,limit,move){
 const total=Math.max(1,Math.ceil(n/limit));button(box,'‹',()=>move(i-1)).disabled=i===0;
 add(box,'span',n+' risultati · '+(i+1)+' / '+total,'note');button(box,'›',()=>move(i+1)).disabled=i+1>=total
}
function resetFilters(){
 mode='nodes';regPage=0;for(const k of ['rOutcome','rRoot','rStatus','searchAll'])$(k).value=''
}
function register(){
 const box=$('regList'),pagesBar=$('regPages');box.replaceChildren();pagesBar.replaceChildren();$('filters').hidden=mode!=='nodes';
 if(mode==='formal'){formalCards(box);return}
 if(mode==='tasks'){
  for(const t of original.tasks){const d=add(box,'details');add(d,'summary',t.id+' · '+t.titolo);add(d,'p',t.descrizione);add(d,'p','Criterio · '+t.accettazione);add(d,'p',[t.agente,t.stato,'priorità '+t.priorita].join(' · '),'note')}
  return
 }
 if(mode==='issues'){
  add(box,'h3','Controllo dei collegamenti');
  const gaps=original.bridges.filter(([a,b])=>!base.has(a)||!base.has(b));
  add(box,'p',gaps.length+' ponti con destinazione o origine assente. I riferimenti sono conservati.');
  gaps.forEach(([a,b])=>button(box,a+' → '+b,()=>openNode(base.has(a)?a:b),'resultLine'));
  const conflicts=[...index.values()].filter(n=>n.row?.conflict);
  add(box,'p',conflicts.length+' disaccordi fra i due verificatori nelle ricerche locali.');conflicts.forEach(n=>line(box,n));
  add(box,'p','Fonte importata · '+original.provenance[0].source+' · SHA-256','note');
  add(box,'pre',original.provenance[0].sha256);
  add(box,'p','Le schede storiche conservano i verdetti originali. I nuovi rami non modificano le revisioni precedenti. Il confronto con un profilo finito non prova identità matematica.');
  return
 }
 const q=$('searchAll').value.trim().toLowerCase(),items=[...index.values()].filter(n=>
  (!$('rRoot').value||n.radice===$('rRoot').value)&&(!$('rOutcome').value||n.esito===$('rOutcome').value)&&
  (!$('rStatus').value||n.stato===$('rStatus').value)&&searchIndex.get(n.id).includes(q));
 pages(pagesBar,regPage,items.length,24,v=>{regPage=v;register();$('register').scrollIntoView()});
 for(const n of items.slice(regPage*24,regPage*24+24))line(box,n,state(n))
}
function frontier(){
 const el=$('frontier'),saved=$('savedRuns');el.replaceChildren();saved.replaceChildren();
 const candidates=[...index.values()].filter(n=>n.local&&n.row.parent!==null).sort((a,b)=>b.row.priority-a.row.priority||a.row.depth-b.row.depth);
 if(!candidates.length)add(el,'p','Nessuna esplorazione ancora. La prima campagna proporrà i nodi da controllare.');
 const seen=new Set();
 for(const n of candidates){
  const k=n.jobId+'/'+(n.row.group||'?');if(seen.has(k))continue;
  seen.add(k);line(el,n,n.radice+' · '+n.esito+' · priorità '+n.row.priority);
  if(seen.size>=20)break
 }
 for(const j of [...runs.values()].reverse())line(saved,index.get(runId(j,0)),j.rows.length+' nodi · '+new Date(j.created).toLocaleString('it-IT'))
}
// A worker waits for the durable write before calculating the next batch.
function campaignWorkerMain(){
 let iterator;
 self.onmessage=({data})=>{
  try{
   if(data.config){
    const engine=MDA(data.spaces);
    iterator=MDAResearch(engine,MDACheck(engine)).run(data.config,data.resume,data.interval)
   }
   for(;;){
    const {value,done}=iterator.next();
    if(done)return;
    self.postMessage(value);
    if(value.checkpoint||value.done)return
   }
  }catch(error){self.postMessage({error:error.message})}
 }
}
function compute(c,progress=null,resume=null){
 return new Promise((ok,no)=>{
  engine.compile(c);
  const rows=resume?resume.rows.slice():[];
  const script=$('engine').textContent+'\n('+campaignWorkerMain.toString()+')()';
  const url=URL.createObjectURL(new Blob([script],{type:'text/javascript'}));
  const w=new Worker(url);URL.revokeObjectURL(url);
  let settled=false,pauseRequested=false;
  const timer=setTimeout(()=>end(null,'Tempo massimo raggiunto'),160000);
  function end(data,error){
   if(settled)return;
   settled=true;clearTimeout(timer);w.terminate();campaignWorker=null;
   if(error)no(Error(error));else ok(data)
  }
  campaignWorker=()=>{
   if(!progress)return end(null,'Ciclo fermato');
   pauseRequested=true;
   $('planText').textContent='Salvataggio in corso…'
  };
  w.onerror=e=>end(null,e.message||'Il browser ha bloccato il processo');
  w.onmessage=async({data:r})=>{
   if(settled)return;
   if(r.error)return end(null,r.error);
   if(r.row)rows.push(r.row);
   if(r.checkpoint){
    try{
     await progress(r.checkpoint);
     if(settled)return;
     if(pauseRequested||cancelled)return end(null,'In pausa');
     w.postMessage({continue:true})
    }catch(error){end(null,error.message)}
   }else if(r.done)end({id:Date.now().toString(16)+crypto.getRandomValues(new Uint32Array(1))[0].toString(16),created:Date.now(),config:c,rows,status:'done',summary:r})
  };
  w.postMessage({spaces:SPACES,config:c,resume,interval:progress?4:0})
 })
}
// One resumable plan. Jobs and the next cursor are committed together.
let plan=null;
function readPlan(){
 return new Promise((ok,no)=>{
  const req=db.transaction('plans').objectStore('plans').get('current');
  req.onsuccess=()=>ok(req.result||null);req.onerror=()=>no(req.error)
 })
}
function showPlan(){
 $('resumeBox').hidden=!plan;
 $('resumeCampaign').disabled=pending;
 $('clearPlan').disabled=pending;
 $('beginCampaign').disabled=pending||!!plan;
 if(!plan)return;
 $('planText').textContent=(pending?'In corso':'In pausa')+' · '+plan.done.length+' ricerche concluse · '+plan.queue.length+' in coda';
 const saved=plan.checkpoint?.cursor;
 const part=saved?saved.next+' formule già verificate su '+saved.queue.length+' generate. ':'';
 $('planNext').textContent=part+'Ricerca · '+plan.queue[0].name+' · fino a '+plan.queue[0].size+' punti. '+(db?'Ripresa automatica dell’archivio alla riapertura.':'Solo in memoria. Esporta prima di chiudere.');
}
function checkPlan(value,known,ids){
 if(value.version!=='MDA-PLAN/1'||value.source!==original.provenance[0].sha256||
    !Array.isArray(value.queue)||!value.queue.length||value.queue.length>40||
    !Array.isArray(value.done)||value.done.length>80||!value.done.every(id=>ids.has(id))||
    typeof value.follow!=='boolean')throw Error('Piano di ricerca incompatibile.');
 for(const c of value.queue){
  if(!known.has(c.anchor)||typeof c.name!=='string'||c.name.length>200||
     c.depth>8||c.max>120||c.online!==false)throw Error('Ricerca in coda non valida.');
  engine.compile(c)
 }
 return value
}
async function commitPlan(next,batch=[]){
 const updated=next?{...next,revision:crypto.getRandomValues(new Uint32Array(4)).join('-')}:null;
 if(db)await new Promise((ok,no)=>{
  const tx=db.transaction(['plans','runs'],'readwrite'),plans=tx.objectStore('plans');
  const req=plans.get('current');
  let conflict=false;
  req.onsuccess=()=>{
   if(req.result?.revision!==plan?.revision){conflict=true;tx.abort();return}
   for(const job of batch)tx.objectStore('runs').add(job);
   if(updated)plans.put(updated,'current');else plans.delete('current')
  };
  tx.oncomplete=()=>ok();
  tx.onabort=()=>no(Error(conflict?'Campagna modificata in un’altra scheda. Riapri la pagina.':'Salvataggio fallito. La coda precedente è conservata.'))
 });
 plan=updated;
 if(batch.length)await remember(batch,true);
 showPlan()
}
function lock(flag){
 pending=flag;$('cancelCampaign').disabled=!flag;
 $('recover').disabled=flag;$('go').disabled=flag||active;$('direct').disabled=flag||active;
 showPlan()
}
async function campaign(resume=false){
 if(active||pending||resume!==!!plan){notify('Attendi il completamento della ricerca corrente.',true);return}
 const box=$('campaignState');box.replaceChildren();
 lock(true);cancelled=false;
 try{
  if(!resume){
   const seeds=[...$('seeds').querySelectorAll('input:checked')].map(e=>e.value);
   const goal=$('cGoal').value===''?'':formula(+$('cGoal').value),follow=$('autoFollow').checked;
   const depth=+$('cDepth').value,max=+$('cMax').value,size=+$('cSize').value;
   if(!seeds.length||![depth,max].every(Number.isInteger)||depth<1||depth>8||max<2||max>120)
    throw Error('Scegli una radice, 1–8 passi e 2–120 nodi per radice.');
   const queue=seeds.map(id=>{
    const c={...configFor(base.get(id)),depth,max,size,goal,online:false,strategy:$('alternate').checked?'profiles-v1':'levels'};
    return {...c,size:engine.compile(c).modelSize}
   });
   await commitPlan({version:'MDA-PLAN/1',source:original.provenance[0].sha256,follow,done:[],queue});
  }
  while(plan&&!cancelled){
   const [c,...queue]=plan.queue;
   const msg=add(box,'p',c.name+' · in elaborazione…');
   const j=await compute(c,async checkpoint=>{
    await commitPlan({...plan,checkpoint});
    msg.textContent=c.name+' · '+checkpoint.cursor.next+' formule verificate';
   },plan.checkpoint);
   const model=MDACofinite(engine);
   const suggestion=j.summary.suggestions?.find(s=>!model.separate(nextConfig(j,s).source,j.summary.goalFormula));
   if(plan.follow&&!c.repair&&suggestion)queue.unshift(nextConfig(j,suggestion));
   const done=[...plan.done,j.id];
   await commitPlan(queue.length?{...plan,queue,done,checkpoint:null}:null,[j]);
   msg.textContent=c.name+' · '+j.rows.length+' nodi · '+j.rows.filter(different).length+' distinzioni'+(j.summary.cut?' · limite raggiunto':'');
   const separated=j.rows.filter(r=>!r.conflict&&
    (model.separate(r.formula,j.summary.goalFormula)||model.separate(j.summary.goalFormula,r.formula)));
   if(separated.length)button(msg,separated.length+' confronti distinti su ℕ',()=>openNode(runId(j,separated[0].id)));
   button(msg,'Apri',()=>openNode(runId(j,0)),'link');
   if(!plan)add(box,'p','Campagna conclusa · '+done.length+' ricerche.');
   if($('stepCampaign').checked)break
  }
 }catch(e){add(box,'p',cancelled?'In pausa. Riprendi dall’ultimo salvataggio.':e.message)}
 finally{lock(false)}
}
function exportArchive(){
 // External files contain a cursor position only. Recompute the prefix on import.
 const portable=plan?{...plan,checkpoint:undefined,replayTo:plan.checkpoint?.cursor.next||0}:null;
 const archive={format:'MDA-NET/1',plan:portable,source:original.provenance[0].sha256,runs:[...runs.values()]};
 const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(archive)],{type:'application/json'}));
 a.download='MDA-rete-'+new Date().toISOString().slice(0,10)+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2500)
}
async function importArchive(file){
 if(active||pending){notify('Attendi la conclusione del ciclo.',true);return}
 lock(true);cancelled=false;
 try{
  if(file.size>50000000)throw Error('Archivio oltre 50 MB.');
  const a=JSON.parse(await file.text());
  if(a.format!=='MDA-NET/1'||a.source!==original.provenance[0].sha256||!Array.isArray(a.runs))throw Error('Formato o rete di origine incompatibile.');
  const staged=[],ids=new Set(),known=new Set(index.keys());
  for(const [k,obj] of a.runs.entries()){
   if(!/^[a-f0-9]{6,40}$/.test(obj.id)||ids.has(obj.id)||!Number.isSafeInteger(obj.created))throw Error('Identificatore o data non validi.');
   ids.add(obj.id);
   if(runs.has(obj.id)){
    if(JSON.stringify(runs.get(obj.id).config)!==JSON.stringify(obj.config))throw Error('ID in conflitto con una ricerca esistente.');
    continue
   }
   if(obj.config.anchor&&!known.has(obj.config.anchor))throw Error('Manca il genitore '+obj.config.anchor);
   notify('Ricalcolo offline di '+(k+1)+' / '+a.runs.length+' · i verdetti importati non sono considerati prove.');
   if(typeof obj.config.name!=='string'||obj.config.name.length>200||typeof obj.config.query!=='string'||obj.config.query.length>180)throw Error('Metadati non validi');
   const j=await compute({...obj.config,online:false});
   j.id=obj.id;j.created=obj.created;j.config=obj.config;
   if(Array.isArray(obj.papers))j.papers=obj.papers.slice(0,6).map(p=>({title:[safeText(p.title?.[0])],DOI:safeText(p.DOI)}));
   j.rows.forEach(r=>known.add(runId(j,r.id)));staged.push(j)
  }
  if(a.plan&&!plan){
   const incoming=checkPlan({...a.plan,checkpoint:null},known,ids);
   const count=incoming.replayTo||0;
   delete incoming.replayTo;
   if(count){
    if(!Number.isInteger(count)||count<=0||count>=incoming.queue[0].max)throw Error('Posizione di ripresa non valida.');
    notify('Ricontrollo delle '+count+' formule precedenti alla pausa…');
    let recovered=null;
    try{
     await compute(incoming.queue[0],async state=>{
      if(state.cursor.next===count){recovered=state;throw Error('Prefisso ricostruito')}
     })
    }catch(e){if(!recovered)throw e}
    if(!recovered)throw Error('La posizione salvata non è riproducibile.');
    incoming.checkpoint=recovered
   }
   await commitPlan(incoming,staged)
  }else{
   await remember(staged);
   if(a.plan&&plan)notify('La coda locale è stata conservata. Importati soltanto i risultati.')
  }
  if(!staged.length)notify('Nessuna nuova ricerca da importare.');
  view('campaign')
 }catch(e){notify('Importazione annullata. '+e.message,true)}finally{lock(false);$('backupFile').value=''}
}
function bind(){
 guide=startView({compute,remember,openNode,runId,lock,isBusy:()=>active||pending,view,runs,
  rootFor:id=>base.has(id)?id:null,hasPlan:()=>!!plan,exploreRow:id=>explore(index.get(id))});
 document.body.dataset.screen='start';
 const intro=add($('campaignState').parentElement,'details');
 add(intro,'summary','Riproduci la campagna di riferimento');
 add(intro,'p','Esegue offline 19 ricerche, comprese 7 esplorazioni M9. Aggiunge 166 nodi senza duplicare i cicli già presenti. Confronta le impronte dei certificati con quelli compilati durante lo sviluppo.');
 const replay=button(intro,'Riproduci 19 ricerche',async()=>{
  if(pending||active)return;
  replay.disabled=true;
  try{await importArchive(new Blob([JSON.stringify(FORMAL.reference)]))}finally{replay.disabled=false}
 });
 button(intro,'Riproduci 92 ricerche · 13 dicembre',()=>importArchive(new Blob([JSON.stringify(FORMAL.archive)])));
 $('lookLocal').onclick=()=>{
  const keys=$('lookup').value.toLowerCase().trim().split(/\s+/).filter(t=>t.length>=2);
  const el=$('localSources');el.replaceChildren();
  if(!keys.length){add(el,'p','Inserisci almeno una parola.');return}
  const found=[...base.values()].filter(n=>n.letteratura||n.esito==='nota'||n.prova==='letteratura')
   .map(n=>({n,score:keys.filter(k=>searchIndex.get(n.id).includes(k)).length}))
   .filter(v=>v.score).sort((a,b)=>b.score-a.score);
  add(el,'p',found.length+' schede pertinenti per parole chiave · prime 20. Le fonti originali vanno controllate.','note');
  found.slice(0,20).forEach(({n})=>line(el,n))
 };

 for(const b of document.querySelectorAll('[data-section]'))b.onclick=()=>view(b.dataset.section);
 $('overview').onclick=()=>openNode(base.has(index.get(current)?.radice)?index.get(current).radice:'T2',true);
 $('previous').onclick=()=>{if(back.length){[current,wide,page]=back.pop();zoom=1;paint()}};
 $('plus').onclick=()=>{zoom=Math.min(3,zoom+.5);paint()};$('minus').onclick=()=>{zoom=Math.max(1,zoom-.5);paint()};
 $('bridges').onchange=paint;
 $('findNode').oninput=()=>{
  const text=$('findNode').value.trim().toLowerCase(),el=$('quickResults');el.replaceChildren();if(!text)return;
  const matches=[...index.values()].filter(n=>searchIndex.get(n.id).includes(text)).sort((a,b)=>Number(b.id.toLowerCase()===text)-Number(a.id.toLowerCase()===text));
  if(!matches.length)add(el,'p','Nessun risultato');
  for(const n of matches.slice(0,12)){
   const b=line(el,n);b.onclick=()=>{el.replaceChildren();$('findNode').value='';openNode(n.id)}
  }
 };
 $('startCustom').onclick=()=>{anchorTo(null);view('lab')};
 for(const [id,values] of [['rRoot',roots().map(r=>r.id).concat('MIE')],['rOutcome',[...new Set([...base.values()].map(n=>n.esito).filter(Boolean))].concat(['testimone ricontrollato','testimone da rivedere','conflitto','campione finito','deduzione logica','incompleta'])],['rStatus',['proposto','verificato','in letteratura','chiuso','sospeso','bozza locale']]]){
  add($(id),'option','Tutti').value='';
  for(const value of values)add($(id),'option',id==='rRoot'?(value==='MIE'?'Ricerche personali':value+' · '+describe(base.get(value))):value).value=value;
  $(id).onchange=()=>{regPage=0;register()}
 }
 $('searchAll').oninput=()=>{regPage=0;register()};
 for(const [id,value] of [['showNodes','nodes'],['showTasks','tasks'],['showIssues','issues'],['showFormal','formal']])$(id).onclick=()=>{mode=value;register()};
 for(const n of roots().filter(n=>mappings[n.id])){
  const label=add($('seeds'),'label','','check'),ck=add(label,'input');ck.type='checkbox';ck.value=n.id;ck.checked=['T0','T2','CHIU'].includes(n.id);label.append(describe(n))
 }
 $('setAll').onclick=()=>{let cs=[...$('seeds').querySelectorAll('input')],v=cs.some(c=>!c.checked);cs.forEach(c=>c.checked=v);$('setAll').textContent=v?'Deseleziona':'Seleziona tutte'};
 $('beginCampaign').onclick=()=>campaign(false);
 $('resumeCampaign').onclick=()=>campaign(true);
 $('clearPlan').onclick=async()=>{
  if(pending||!plan||!confirm('Rimuovere le ricerche ancora in coda? I risultati conclusi resteranno nella rete.'))return;
  lock(true);
  try{await commitPlan(null)}catch(e){notify(e.message,true)}finally{lock(false)}
 };
 showPlan();
 $('cancelCampaign').onclick=()=>{cancelled=true;campaignWorker?.()};
 $('backup').onclick=()=>{exportArchive();$('moreTools').open=false};$('recover').onclick=()=>$('backupFile').click();
 $('backupFile').onchange=e=>{if(e.target.files[0])importArchive(e.target.files[0])};
}
async function init(){
 try{
  const packed=Uint8Array.from(atob($('networkData').textContent.trim()),c=>c.charCodeAt(0));
  const stream=new Blob([packed]).stream().pipeThrough(new DecompressionStream('gzip'));
  original=await new Response(stream).json();
  for(const n of original.nodes)base.set(n.id,n);
  try{
   db=await openDB();
   for(const j of (await access(false)).sort((x,y)=>x.created-y.created))runs.set(j.id,j)
  }catch{notify('Archivio del browser non disponibile. Esporta i dati prima di chiudere.',true)}
  rebuild();
  if(db)try{
   const saved=await readPlan();
   if(saved)plan=checkPlan(saved,new Set(index.keys()),new Set(runs.keys()))
  }catch(e){notify('Impossibile ripristinare la coda. '+e.message,true)}
  bind();stats();paint();
  $('archiveStatus').textContent=original.changes.length+' revisioni · '+original.tasks.length+' compiti · '+(db?'Archivio del browser attivo.':'Memoria temporanea.')+' Esporta l’archivio delle esplorazioni prima di spostare il file. I nodi storici sono inclusi nell’app.';
  document.body.dataset.ready='true'
 }catch(e){
  $('start').hidden=true;$('atlas').hidden=true;$('lab').hidden=false;notify('Rete non caricata. Prova con un browser aggiornato. '+e.message,true)
 }
}
return {formalCards,library,card,init,record,anchorTo,view,proofPanel,openNode,get anchor(){return anchor},get size(){return index.size},get ready(){return !!original}};
})();
Network.init();
