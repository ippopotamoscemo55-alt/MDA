'use strict';
// Exercise the same source generator as the browser and the local service.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawnSync}=require('node:child_process'),assert=require('node:assert/strict');
const engine=require('../engine')([]);
const lean=require('../certificate')(engine,require('../checker')(engine));
const A='(open A)',B='(closed A)',wrap=t=>'(all A S '+t+')';
const paths=[
 ['(all A S (sub A A))','(all A S (sub A (cl A)))','(all A O (sub A (cl A)))','(ex A O (sub A (cl A)))'],
 ['(ex A C (open A))','(ex A S (open A))'],
 ['(all A S (closed A))','(all A C (closed A))','(ex A C (closed A))'],
 ['(ex A O (open A))','(ex A S (open A))'],
 ['(ex A S (all x X (in x A)))','(all x X (ex A S (in x A)))'],
 ['(all x X (in x (sing x)))','(all x X (in x (cl (sing x))))'],
 ['(all f F (open (@union f)))','(ex f F (open (@union f)))'],
 ['(ex A S (and (open A) (closed A)))','(ex A S (or (open A) (closed A)))']
];
const basic=['(and '+A+' '+B+')','(or '+A+' '+B+')'];
for(const [f,g] of [
 ['(same A A)','(sub A A)'],['(iff '+A+' '+B+')','(imp '+A+' '+B+')'],
 ['(sub (cl A) A)','(sub A A)'],['(sub A (int A))','(sub A A)','(sub A (cl A))'],
 ['(sub A (meet A A))','(sub A (join A A))'],
 ['(disj (cl A) A)','(disj A A)'],['(disj A (cl A))','(disj A A)']
])paths.push([f,g].map(wrap));
for(const [context,rev] of [['(not _)',true],['(imp _ '+B+')',true],['(imp '+B+' _)'],['(and _ '+A+')'],['(and '+A+' _)'],['(or _ '+A+')'],['(or '+A+' _)']]){
 const pair=basic.map(t=>wrap(context.replace('_',t)));
 paths.push(rev?pair.reverse():pair)
}
for(const ctx of ['(cl _)','(int _)','(meet _ A)','(meet A _)','(join _ A)','(join A _)','(neg _)']){
 const pair=['(int A)','(cl A)'].map(t=>wrap('(sub A '+ctx.replace('_',t)+')'));
 paths.push(ctx==='(neg _)'?pair.reverse():pair)
}
const atom=wrap(A),neg='(not (not '+atom+'))';
paths.push([atom,neg],[neg,atom]);
for(const pair of [[atom,wrap(B)],[wrap(B),atom]]){
 paths.push(['(and '+pair.join(' ')+')',atom],[atom,'(or '+pair.join(' ')+')'])
}
// Rename every bound occurrence, preserving its binder even across sibling scopes.
function rename(t,env=new Map()){
 if(typeof t==='string')return env.get(t);
 const [op,x,k,b]=t;
 if(op==='all'||op==='ex'){
  const name='bound'+env.size;
  return [op,name,k,rename(b,new Map(env).set(x,name))]
 }
 return [op,...t.slice(1).map(a=>rename(a,env))]
}
for(const {formula} of require('../corpus.json')){
 const renamed=engine.print(rename(engine.parse(formula)));
 const pair=[formula,renamed];
 assert.ok(lean.pathProof(pair)?.equivalent,formula);
 paths.push(pair)
}
if(process.env.MDA_ALL_MOVES==='1'){
 for(const {formula:source} of require('../corpus.json')){
  for(const {row} of engine.run({source,max:250,size:1,depth:1,structural:true,domains:true,flip:true,swap:true})){
   const d=row?.transformation?.effect;
   if(!d||d==='unknown')continue;
   const pair=[source,row.formula];paths.push(d==='strengthen'?pair.reverse():pair)
  }
 }
}
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'mda-path-'));
try{
 const file=path.join(dir,'Paths.lean');
 function batch(start){return paths.slice(start,start+70).map((p,i)=>{
  const proof=lean.pathProof(p);assert.ok(proof,JSON.stringify(p));
  return (i===0?proof.source():proof.body).replaceAll('MDAPath','Path'+(i+start))
 }).join('\n')}
 function run(text){
  fs.writeFileSync(file,text);
  const out=spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:120000});
  if(out.error)throw out.error;return out
 }
 for(let i=0;i<paths.length;i+=70){
 const ok=run(batch(i));
 const err=ok.stdout.indexOf('error:');
 assert.equal(ok.status,0,'Batch '+i+' '+ok.signal+' '+ok.stdout.slice(Math.max(0,err-80),err+1200)+ok.stderr);
 assert.ok(!ok.stdout.includes('sorryAx'));
 }
 const broken=run(lean.pathProof(paths[0]).source().replace('subR enlarge','subL enlarge'));
 assert.notEqual(broken.status,0);assert.match(broken.stdout,/error:/);
 const left='(all x X (ex y X (open (sing x))))';
 const right='(all a X (ex b X (open (sing a))))';
 const bad='(all a X (ex b X (open (sing b))))';
 assert.equal(lean.pathProof([left,bad]),null);
 // Change both printed text and AST, leaving the proposed proof untouched.
 const combined=run(lean.batch([...paths,[left,right],[right,left]]).source());
 assert.equal(combined.status,0,combined.stdout.slice(-1000));
 assert.match(combined.stdout,/MDABatch.equivalent/);assert.doesNotMatch(combined.stdout,/sorryAx/);
 const forged=lean.pathProof([left,right]).source()
  .replace(lean.syntax(engine.parse(right)),lean.syntax(engine.parse(bad))).replace(right,bad);
 const rejected=run(forged);
 assert.notEqual(rejected.status,0);assert.match(rejected.stdout,/error:/);
 const t2=require('../corpus.json').find(c=>c.id==='T2').formula;
 const request={kind:'gap',source:'(and (or '+engine.print(rename(engine.parse(t2)))+' (and '+atom+' (all x X (open (sing x))))) (and (all A C (open A)) (or (all A O (closed A)) (all A S (closed A)))))'};
 const gap=spawnSync(process.execPath,[path.join(__dirname,'emit.js')],{input:JSON.stringify(request),encoding:'utf8'});
 assert.equal(gap.status,0,gap.stderr);
 const checked=run(gap.stdout);assert.equal(checked.status,0,checked.stdout.slice(-1000));
 assert.match(checked.stdout,/MDAGap.result/);
 console.log('MoveProof: '+paths.length+' paths accepted, wrong polarity rejected')
}finally{fs.rmSync(dir,{recursive:true,force:true})}
