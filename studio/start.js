'use strict';
// The guided view uses the same worker, archive and independent checker as campaigns.
function infiniteCard(box,hit){
 const card=add(box,'div','','teach');
 add(card,'b','Controesempio infinito · ℕ con la topologia cofinita');
 add(card,'p','Un aperto non vuoto contiene tutti i naturali da una certa soglia in poi. Il complemento di {x} li contiene da x + 1 in poi. Il singoletto è quindi chiuso e non è aperto.');
 if(hit.conclusion==='.hausdorff')add(card,'p','Due aperti non vuoti contengono entrambi il massimo delle loro soglie. Non si possono separare 0 e 1 con aperti disgiunti.');
 if(hit.prior){
  const gap=finiteGap.match(hit.right);if(gap)gapPanel(card,gap);
  add(card,'b',hit.conclusion==='.hausdorff'?'Risultato noto · precedente esplicito':'Risultato noto · conseguenza del precedente');
  add(card,'p','La fonte propone di mostrare che la topologia cofinita su un insieme infinito è T₁ e non è di Hausdorff. Uno spazio discreto sarebbe di Hausdorff.');
  const link=add(card,'a','IIT Guwahati · Topology, esercizio 2.25');
  link.href='https://www.iitg.ac.in/rksri/MA549%20Topology%20lecture%20notes%202023.pdf#page=16';link.target='_blank';link.rel='noopener noreferrer'
 }else add(card,'p','Novità bibliografica da verificare. La confutazione usa un modello classico.');
 verifyLean(card,{kind:'cofinite',left:hit.left,right:hit.right},FORMAL.Cofinite+hit.proof);
 const d=add(card,'details');add(d,'summary','Controlla la prova in Lean');
 add(d,'p','Il file include il modello e le due formule. Lean ricostruisce i testi e controlla i valori di verità. Il browser non esegue Lean.');
 add(d,'pre',hit.proof);
 button(d,'Scarica la prova',()=>{
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([FORMAL.Cofinite,hit.proof],{type:'text/plain'}));
  a.download='Cofinite.lean';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2500)
 })
}
function showFailure(p,w,formula){
 const trace=[];
 try{
  if(MDACheck(engine).arena(w)(formula,{left:750000},trace)!==false)return
 }catch{return}
 const fail=trace.pop();
 if(!fail?.failed)return;
 const set=a=>a.length?'{'+a.join(', ')+'}':'∅';
 const text=({domain:d,value:v})=>d==='X'?v:d==='F'?(v.length?'{'+v.map(set).join(', ')+'}':'∅'):set(v);
 const why=add(p,'details','','whyFailed');
 add(why,'summary','Perché la conclusione fallisce');
 if(trace.length)add(why,'p','Scegli '+trace.map(v=>v.variable+' = '+text(v)).join(', ')+'.');
 if(fail.choices!==null)add(why,'p','Nessuno dei '+fail.choices+' valori ammessi per '+fail.failed[1]+' soddisfa la richiesta.');
 add(why,'p','Questa condizione è falsa per la scelta indicata.','note');
 add(why,'p',human(fail.failed),'math');
}
function startView({compute,remember,openNode,runId,lock,isBusy,view,runs,rootFor,hasPlan,exploreRow}){
 const pick=id=>FORMAL.corpus.find(v=>v.id===id);
 const lessons=[
  {id:'T0',name:'T₀  ·  Da “oppure” a “e”',left:'Basta un verso',right:'Servono entrambi i versi',
   note:'Per due punti distinti, un aperto deve contenere il primo ed escludere il secondo, e un altro deve fare il contrario.',
   rules:'entrambi: (or $a $b) => (and $a $b)',question:'La seconda richiesta è più forte?'},
  {id:'T1',name:'T₁  ·  Da chiuso ad aperto',left:'Singoletti chiusi',right:'Singoletti aperti',
   note:'Ogni singolo punto deve formare un aperto. Per unione, ogni sottoinsieme è allora aperto.',
   rules:'apri: (closed $a) => (open $a)',question:'Ogni spazio T₁ è discreto?'},
  {id:'T2',name:'Hausdorff  ·  Scegli un intorno in anticipo',left:'Conosci entrambi i punti',right:'Scegli prima di conoscere y',
   note:'Fissato x, scegli un solo intorno aperto U di x. Per ogni altro punto y devi trovare un intorno di y disgiunto da U.',
   rules:'',question:'Un unico intorno di x funziona sempre?'}
 ];
 let pair=false,current=null,busy=false;
 const selectors=['scenario','assume','requireProp','tryEdit','tryPair','reversePair','solve'];
 for(const [i,l] of lessons.entries())add($('scenario'),'option',l.name).value=i;
 for(const k of ['assume','requireProp']){
  const groups=new Map();
  for(const v of FORMAL.corpus){
   if(!groups.has(v.area)){
    const group=add($(k),'optgroup');group.label=v.area;groups.set(v.area,group)
   }
   add(groups.get(v.area),'option',v.name).value=v.id
  }
 }
 $('assume').value='T0';$('requireProp').value='T1';
 function present(){
  const l=lessons[+$('scenario').value],a=pick(pair?$('assume').value:l.id);
  const c={source:a.formula,goal:pair?pick($('requireProp').value).formula:'',name:pair?a.name+' ⇒ '+pick($('requireProp').value).name:l.name,
   anchor:rootFor(a.id),rules:pair?'':l.rules,swap:!pair&&!l.rules,flip:false,domains:false,structural:false,pairs:true,
   depth:pair?0:1,max:pair?1:2,size:4,query:a.query,grammar:'',online:false,version:'MDA/1',
   guide:pair?{a:a.id,b:$('requireProp').value}:{lesson:l.id}};
  c.size=engine.compile(c).modelSize;
  const b=pair?pick($('requireProp').value):null;
  // Preview exactly the selected edit, without evaluating the whole corpus.
  const root=engine.validate(engine.parse(a.formula));
  const path={T0:'0.3.3.3.3.2.2.2',T1:'0.3',T2:'0.3'}[l.id];
  const variant=pair?null:[...engine.options(root,path,new Map())].find(m=>
   l.id==='T0'?m.after.startsWith('(and '):l.id==='T1'?m.after.startsWith('(open '):m.label.startsWith('Scambia'));
  return {a,b,l,c,old:root,next:pair?engine.validate(engine.parse(b.formula)):variant.tree}
 }
 function notation(){
  const {old,next}=present();
  $('startLeft').textContent=formatFormula(old);$('startRight').textContent=formatFormula(next)
 }
 function reset(){
  const {a,b,l,c}=present();
  current=null;
  $('answer').hidden=true;$('answer').replaceChildren();
  $('tryScenario').hidden=pair;$('tryCompare').hidden=!pair;
  $('tryEdit').setAttribute('aria-pressed',String(!pair));$('tryPair').setAttribute('aria-pressed',String(pair));
  $('fromLabel').textContent=pair?'IPOTESI':'01  /  PARTENZA';
  $('toLabel').textContent=pair?'CONCLUSIONE':'02  /  MODIFICA';
  $('fromName').textContent=pair?a.name:l.left;$('toName').textContent=pair?b.name:l.right;
  $('fromNote').textContent=a.note;$('toNote').textContent=pair?b.note:l.note;
  $('focusQuestion').textContent=pair?'La prima proprietà implica la seconda?':l.question;
  $('focusLimit').textContent='Esame degli spazi da 0 a '+c.size+' punti, in entrambi i versi.';
  $('solve').textContent='Cerca un controesempio →';notation()
 }
 function refresh(){
  $('pausedLink').hidden=!hasPlan();
  const recent=$('recentFocus');recent.replaceChildren();
  const last=[...runs.values()].reverse().filter(j=>j.config.guide&&j.rows.length).slice(0,4);
  $('continueHere').hidden=!last.length;
  for(const j of last)button(recent,j.config.name,()=>{
   if(busy)return;
   const g=j.config.guide;
   pair=!!g.a;
   if(pair&&pick(g.a)&&pick(g.b)){$('assume').value=g.a;$('requireProp').value=g.b}
   else if(!pair&&lessons.some(l=>l.id===g.lesson))$('scenario').value=lessons.findIndex(l=>l.id===g.lesson);
   else return openNode(runId(j,0));
   reset();
   if(matches(j))answer(j);else openNode(runId(j,0))
  },'resultLine')
 }
 function matches(j){
  const {old,next}=present();
  return j.summary?.goalFormula===engine.print(pair?next:old)&&j.rows[0]?.formula===engine.print(old)&&(pair?j.summary.goalFormula:j.rows[1]?.formula)===engine.print(next)
 }
 function setText(a){return a.length?'{'+a.join(', ')+'}':'∅'}
 function example(p,w,a,b,failed){
  const f=add(p,'div','','smallSpace');
  add(f,'h3','Uno spazio con '+w.n+(w.n===1?' punto':' punti'));
  add(f,'p','Aperti  ·  '+w.opens.map(setText).join('     '),'math');
  if(w.n===2&&w.opens.length===3&&a==='T0'&&b==='T1'){
   const u=w.opens.find(s=>s.length===1),x=u[0],y=1-x;
   add(f,'p','L’aperto '+setText(u)+' contiene '+x+' ed esclude '+y+'. Questo basta per T₀.');
   add(f,'p','Per fare il contrario servirebbe l’aperto {'+y+'}. Manca. Quindi {'+x+'} non è chiuso e T₁ fallisce.');
  }
  if(failed)showFailure(f,w,failed);
  witnessView(f,w)
 }
 function answer(j){
  current=j;
  const {a,b,l}=present(),r=j.rows[pair?0:1],key=pair?'forward':'back',reverse=pair?'back':'forward';
  const p=$('answer');p.replaceChildren();p.hidden=false;
  const status=k=>r.conflict?'review':r[k].witness?r.evidence[k]?.status==='confirmed'?'false':'review':r[k].status==='unknown'?'unknown':'bounded';
  const state=status(key),opposite=status(reverse);
  const first=pair?a.name:l.left,second=pair?b.name:l.right;
  const hit=MDACofinite(engine).separate(j.rows[0].formula,pair?j.summary.goalFormula:r.formula);
  const knownNo=!!hit||(!pair&&l.id==='T2');
  const knownYes=pair&&(a.id===b.id||(a.id==='T2'&&b.id==='T1'));
  const verdict=state==='false'?(pair?'No. Esiste un controesempio.':l.id==='T0'?'Sì, chiedere entrambi i versi è più forte.':'La modifica cambia il risultato.'):
   state==='bounded'?(knownNo?'No. Serve uno spazio infinito per vederlo.':knownYes?'Sì. Vale per ogni spazio topologico.':'Nessun controesempio nel campione'):state==='unknown'?'Ricerca incompleta':'Risultato da ricontrollare';
  add(p,'div','RISULTATO  /  '+r.total+' SPAZI NEL CAMPIONE','eyebrow');add(p,'h2',verdict);
  if(hit&&state==='false')infiniteCard(p,hit);
  if(state==='false'){
   add(p,'p','Lo spazio qui sotto soddisfa «'+first+'», ma non «'+second+'».');
   example(p,r[key].witness,a.id,pair?b.id:l.id==='T0'?'T1':'',pair?j.summary.goalFormula:r.formula);
   if(!pair&&l.id==='T0')add(p,'p','Nel verso opposto l’implicazione è generale. Se entrambi gli aperti esistono, ne esiste certamente almeno uno. La variante equivale a T₁.')
  }else if(state==='bounded'){
   add(p,'p','La prima condizione vale in '+(pair?r.count:j.rows[0].count)+' spazi. In ciascuno di questi vale anche la seconda. Il calcolo da solo lascia aperto il caso generale.');
   if(pair&&a.id===b.id)add(p,'p','Hai scelto la stessa formula nei due campi. Ogni proposizione implica se stessa.','teach');
   if(pair&&a.id==='T2'&&b.id==='T1'){
    add(p,'p','Qui esiste anche una prova generale. Fissato x, ogni y diverso da x ha un intorno aperto che esclude x. La loro unione è il complemento di {x}, dunque {x} è chiuso.','teach');
    generalPanel(p,r.formula,j.summary.goalFormula)
   }
   if(hit)infiniteCard(p,hit);
   if(hit&&['.discrete','.openSingles'].includes(hit.conclusion)&&hit.prior)
    add(p,'p','Su uno spazio finito T₁ ogni insieme è unione finita di singoletti chiusi, quindi è chiuso e anche aperto.','teach');
   if(!pair&&l.id==='T2')Network.formalCards(p,'T2-M8');
   if(!pair&&l.id==='T2')add(p,'p','L’intorno scelto in anticipo deve escludere ogni y diverso da x. Deve quindi coincidere con {x}. Sulla retta euclidea, che è di Hausdorff, nessun singoletto è aperto.','teach')
  }else add(p,'p','Il calcolo ha esaurito il budget oppure manca una conferma indipendente. Non si può concludere.')
  const other=add(p,'details');add(other,'summary','E nel verso opposto?');
  add(other,'p',second+' ⇒ '+first);
  if(opposite==='false')example(other,r[reverse].witness,pair?b.id:'',a.id,j.rows[0].formula);
  else add(other,'p',opposite==='bounded'?'Nessun controesempio nel campione.':'Esito incompleto.');
  const actions=add(p,'div','','actions');
  if(pair)button(actions,'Scambia ipotesi e conclusione',swap,'primary');
  else button(actions,'Continua dalla variante',()=>exploreRow(runId(j,r.id)),'primary');
  button(actions,'Vedi nella rete',()=>openNode(runId(j,r.id)));
  const proof=add(p,'details');add(proof,'summary','Verifiche e certificati');
  Network.proofPanel(proof,r,j);
  $('solve').textContent='Vai al risultato ↓';p.focus({preventScroll:true});p.scrollIntoView({block:'start'})
 }
 function swap(){
  const x=$('assume').value;$('assume').value=$('requireProp').value;$('requireProp').value=x;
  reset();$('tryCompare').scrollIntoView({block:'center'})
 }
 $('reversePair').onclick=swap;
 $('tryEdit').onclick=()=>{pair=false;reset()};
 $('tryPair').onclick=()=>{pair=true;reset()};
 for(const id of ['scenario','assume','requireProp'])$(id).onchange=reset;
 $('pausedLink').onclick=()=>view('campaign');
 $('solve').onclick=async()=>{
  if(current){$('answer').scrollIntoView({block:'start'});return}
  if(busy||isBusy()){ $('answer').hidden=false;$('answer').textContent='Attendi la ricerca già in corso.';return }
  busy=true;lock(true);
  for(const id of selectors)$(id).disabled=true;
  $('solve').textContent='Confronto in corso…';
  try{
   const j=await compute(present().c);
   if(!matches(j))throw Error('La variante calcolata non corrisponde all’anteprima.');
   await remember([j]);refresh();answer(j)
  }catch(e){$('answer').hidden=false;$('answer').textContent=e.message;$('solve').textContent='Riprova'}
  finally{busy=false;lock(false);for(const id of selectors)$(id).disabled=false}
 };
 $('solve').disabled=false;
 $('notation').addEventListener('change',notation);
 reset();refresh();
 return {refresh,compare:id=>{
  if(busy)return;
  pair=true;$('assume').value=id;
  if($('requireProp').value===id)$('requireProp').value=id==='T0'?'T1':'T0';
  reset()
 }}
}
