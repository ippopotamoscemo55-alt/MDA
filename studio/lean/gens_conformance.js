'use strict';
// Generatori della grammatica: regressioni su grammar, confronto esatto di concrete estratto
// (ConcreteJs) con engine.concrete e controllo, sul motore, dell'enunciato di validate_gen:
// un albero accettato con i generatori dà, dopo concrete, un albero accettato senza generatori.
// #eval e asserzioni sul motore, non una prova; la prova è in GenLink.lean e GenQuant.lean.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process');
const assert=require('node:assert/strict');
const e=require('../engine')(require('../spaces.json'));
const {typed}=require('./trees')();
const Q=s=>JSON.stringify(s);
function val(v){
 if(v===undefined)return '.undef';
 if(typeof v==='string')return '(.str '+Q(v)+')';
 if(Array.isArray(v))return '(.arr ['+v.map(val).join(', ')+'])';
 if(v instanceof Map)return '(.map ['+[...v].map(([k,w])=>'('+Q(k)+', '+val(w)+')').join(', ')+'])';
 if(v&&typeof v==='object')return '(.obj ['+Object.entries(v).map(([k,w])=>'('+Q(k)+', '+val(w)+')').join(', ')+'])';
 throw Error('valore non codificabile');
}
const gensOf=grammar=>e.compile({source:'(all x X (eq x x))',grammar,depth:0,max:1,size:1}).gens;
const rejects=grammar=>{try{gensOf(grammar);return false}catch{return true}};
// Grammatiche ammesse: annidate, ricorsive, di entrambi i tipi.
const grammars=[
 'gen Orb S = (cl (Orb $a)) | (neg (Orb $a))',
 'gen In S = (int $a) | (cl $a)\ngen Out S = (neg (In $a)) | (In (cl $a))',
 'gen P B = (not $a) | (and $a $a)\ngen Q B = (P (not $a)) | (or $a (P $a))',
 'gen M S = (meet $a $a) | (join $a (M $a))\ngen T B = (not (T $a)) | (iff $a $a)',
];
// Regressioni: nomi riservati, tipi incompatibili, parametro ripetuto, alternativa malformata.
const bad=[
 'gen all S = (cl $a)','gen ex B = (not $a)','gen and B = (not $a)','gen open S = (cl $a)',
 'gen G S = (not $a)','gen G B = (cl $a)','gen G S = (cl $b)','gen G S = (meet (meet $a $a) (meet $a (meet $a $a)))',
 'gen G S = (cl $a)\ngen G S = (int $a)','gen G X = (cl $a)','gen G S = (H $a)',
];
for(const g of grammars)assert.ok(!rejects(g),'grammatica rifiutata: '+g);
for(const g of bad)assert.ok(rejects(g),'grammatica accettata: '+g);
// Controesempio all'ipotesi GensOk: con un generatore chiamato all, validate tratta il nodo come
// quantificatore e concrete come generatore. grammar lo esclude; la Map costruita a mano no.
{
 const g=new Map([['all',{sort:'b',options:[]}]]),t=['all','x','X',['eq','x','x']];
 e.validate(t,g);
 assert.equal(e.concrete(t,g),'x');
 assert.throws(()=>e.validate(e.concrete(t,g)));
}
// Nome di un generatore usato anche come variabile legata: i generatori si riconoscono solo in testa
// a un nodo, le variabili solo come foglie, quindi i due ruoli non si confondono.
{
 const g=gensOf('gen P B = (not $a) | $a');
 const t=e.validate(e.parse('(all P X (P (eq P P)))'),g),c=e.concrete(t,g);
 assert.equal(e.print(c),'(all P X (eq P P))');
 assert.deepEqual(e.validate(c),c);
 assert.throws(()=>e.validate(e.parse('(all P S (P P))'),g));
}
// Righe reali di run con grammatica: la formula registrata è print(concrete(pattern)) e,
// riletta con parse e validate senza generatori, ridà lo stesso albero concreto.
let rowsChecked=0;
for(const [source,grammar,goal] of [
 ['(all A S (same (Orb A) (Orb A)))',grammars[0],'(all A S (sub A (cl A)))'],
 ['(all A S (sub (int A) (Out A)))',grammars[1]],
 ['(all A S (Q (sub A A)))',grammars[2]],
 ['(all A S (all B S (T (sub (M A) (join A B)))))',grammars[3]]]){
 const cfg={source,grammar,goal,depth:2,max:25,size:3},gens=gensOf(grammar);
 for(const ev of e.run(cfg)){
  if(ev.done)break;
  const r=ev.row;
  const c=e.concrete(e.validate(e.parse(r.pattern),gens),gens);
  assert.equal(e.print(c),r.formula);
  assert.deepEqual(e.validate(e.parse(r.formula)),c);
  rowsChecked++;
 }
}
assert.ok(rowsChecked>0);
// Alberi con generatori: si avvolge un sottoalbero del tipo giusto, anche più volte.
let seed=4242;const rnd=n=>(seed=(seed*1103515245+12345)%2147483648)%n;
function wrap(t,gens,depth){
 if(!Array.isArray(t))return rnd(3)===0?wrapLeaf(t,gens):t;
 if(['all','ex'].includes(t[0]))return [t[0],t[1],t[2],wrap(t[3],gens,depth+1)];
 const u=[t[0],...t.slice(1).map(v=>wrap(v,gens,depth+1))];
 const names=[...gens.keys()];const n=names[rnd(names.length)];
 return rnd(3)===0?[n,u]:u;
}
function wrapLeaf(t,gens){const names=[...gens.keys()];return [names[rnd(names.length)],t]}
const cases=[];
for(const grammar of grammars){
 const gens=gensOf(grammar);
 for(let i=0;i<120;i++){
  const t=typed('b',new Map(),0);if(Q(t).includes('null'))continue;
  for(const u of [t,wrap(t,gens,0),wrap(wrap(t,gens,0),gens,0)]){
   let ok=true;try{e.validate(u,gens)}catch{ok=false}
   const c=e.concrete(u,gens);
   if(ok){
    // Enunciato di validate_gen sul motore: l'albero concretizzato è accettato senza generatori.
    e.validate(c);
   }
   cases.push({t:u,gens,ok,c});
  }
 }
}
// Generatori con arità o tipo sbagliati, foglia generatore, generatore annidato in un quantificatore.
{
 const gens=gensOf(grammars[0]);
 for(const t of [['all','A','S',['open',['Orb','A','A']]],['all','A','S',['open',['Orb']]],['all','x','X',['Orb','x']],
   ['all','A','S',['Orb',['open','A']]],['all','A','S',['open',['Orb',['Orb',['Orb','A']]]]],'Orb'])
  {let ok=true;try{e.validate(t,gens)}catch{ok=false}cases.push({t,gens,ok,c:e.concrete(t,gens)})}
}
const accepted=cases.filter(c=>c.ok);
assert.ok(accepted.some(c=>Q(c.t)!==Q(c.c)),'nessun generatore eliminato');
const code=['import ConcreteJs','open MDA.Js','set_option maxRecDepth 100000',
 'def st0 : St := ⟨fun _ => none, 0⟩',
 'def res (t g c : Val) : String := match (MDA.ConcreteJs.concrete 300 t g).run st0 with',
 '  | .ok (v, _) => if decide (reprStr v = reprStr c) then "ok" else "value"',
 '  | .error .fail => "fail" | .error .unsupported => "unsupported" | .error .fuel => "fuel" | .error .limit => "limit"'];
cases.forEach((c,i)=>code.push('def c'+i+' : Val × Val × Val := ('+val(c.t)+', '+val(c.gens)+', '+val(c.c)+')'));
code.push('def all : List (Val × Val × Val) := ['+cases.map((_,i)=>'c'+i).join(', ')+']',
 '#eval IO.println (String.intercalate " " (all.map (fun c => res c.1 c.2.1 c.2.2)))');
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-gens-'));
try{
 const file=path.join(dir,'GensCases.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:600000,env:process.env,maxBuffer:1<<26});
 if(p.error)throw p.error;
 const out=(p.stdout+p.stderr).trim();
 if(p.status!==0)throw Error(out.slice(0,1500));
 const got=out.split('\n').pop().split(' ');
 assert.equal(got.length,cases.length);
 const diff=cases.map((c,i)=>[c,got[i]]).filter(([,g])=>g!=='ok');
 if(diff.length)throw Error(diff.length+' differenze, prima: '+Q(diff[0][0].t)+' Lean '+diff[0][1]);
 console.log('Gens:',grammars.length,'grammars,',rowsChecked,'run rows re-read from text,',bad.length,'rejected grammars,',cases.length,'trees: extracted concrete agrees with engine.js,',
  accepted.length,'accepted ('+accepted.filter(c=>Q(c.t)!==Q(c.c)).length+' with generators), each accepted again after concrete');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
