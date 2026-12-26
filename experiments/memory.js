'use strict';
// A portable notebook contains examples, never executable code or trusted flags.
// Its digest detects accidental changes. Proof authority comes only from replay.
const fs=require('node:fs'),path=require('node:path');
const {createHash}=require('node:crypto');
const {abstract,match,refine}=require('./abstract');
const {withVerifier}=require('./verify_discovery');
const e=require('../studio/engine')([]);
const format='MDA-LEMMA/1';
const digest=x=>createHash('sha256').update(JSON.stringify(x)).digest('hex');
const canonical=x=>e.print(e.validate(e.parse(x)));
function semantics(){
  const files=['engine.js','certificate.js','checker.js','research.js','spaces.json','corpus.json',
    ...['Core','General','Separation','Cofinite','Discovery','OperatorRules','OperatorTable','OperatorOrder','CoverPoint','Masks','Families',
      'Extensional','Encoding','Transfer','LocalConnection'].map(n=>'lean/'+n+'.lean'),
    ...['abstract','discover','operators','order','repair','verify_discovery','counterproof','cofinite_proof','memory'].map(n=>'../experiments/'+n+'.js')];
  return digest(files.map(f=>[f,fs.readFileSync(path.resolve(__dirname,'../studio',f),'utf8')]));
}
function pack(groups){
  if(!Array.isArray(groups))throw Error('Gruppi attesi');
  const unique=new Map();
  for(const training of groups){
    if(!Array.isArray(training))throw Error('Esempi attesi');
    const data=[...new Set(training.map(canonical))].sort();
    const template=abstract(data);
    // Keep distinct training sets even when they generate the same pattern.
    unique.set(digest(data),{template,training:data});
  }
  const contents={format,semantics:semantics(),entries:[...unique.values()]};
  return {...contents,digest:digest(contents)};
}
function validate(book){
  if(!book||book.format!==format||!Array.isArray(book.entries))throw Error('Formato memoria');
  if(book.semantics!==semantics())throw Error('Semantica cambiata: rigenerare e ricontrollare');
  const rebuilt=pack(book.entries.map(x=>x.training));
  if(rebuilt.digest!==book.digest||JSON.stringify(rebuilt.entries)!==JSON.stringify(book.entries))
    throw Error('Esempi o schema modificati');
  // Return only reconstructed data. A recomputed digest cannot grant a verdict.
  return rebuilt;
}
function instantiate(book,targets,run,learn){
  const valid=validate(book);
  if(!Array.isArray(targets))throw Error('Obiettivi attesi');
  const pending=targets.map(canonical),proved=new Map(),attempts=[];

    for(const {training,template} of valid.entries){
      const ids=[];
      pending.forEach((s,i)=>{
        if(proved.has(i))return;
        try{if(match(template,s))ids.push(i)}
        catch(err){if(!err.message.startsWith('Frammento richiesto'))throw err}
      });
      if(!ids.length)continue;
      const result=refine({training,heldOut:ids.map(i=>pending[i])},run,learn);
      const reports=result.generalization?[result.generalization]:
        (result.alternatives??[]).filter(x=>x.accepted).map(x=>x.generalization);
      for(const report of reports){
        if(report.status!=='lean-verified')continue;
        for(const id of report.verifiedInstances)if(id>training.length)
          proved.set(ids[id-training.length-1],{attempt:attempts.length,instance:id,
            batch:report.batch,template:report.template});
      }
      attempts.push({template,ids,result});
    }
    return {digest:valid.digest,attempts,targets:pending.map((source,i)=>({
      source,status:proved.has(i)?'lean-verified':'open',dependency:proved.get(i)}))};
}
function replay(book,targets){
  return withVerifier((run,learn)=>instantiate(book,targets,run,learn),{countermodels:true});
}
// Run an independent direct search on the exact same input to measure coverage.
function compare(book,targets){
  validate(book);
  return withVerifier((run,learn)=>{
    const memory=instantiate(book,targets,run,learn);
    const direct=run(memory.targets.map(t=>({left:'(all x X (eq x x))',right:t.source})));
    const counts={both:0,directOnly:0,memoryOnly:0,refuted:0,unknown:0};
    const outcomes=memory.targets.map((t,i)=>{
      const r=direct.results[i];
      if(t.source!==r.right)throw Error('Obiettivo diverso');
      const via=t.status==='lean-verified',plain=r.status==='lean-verified'&&r.universal;
      if(via&&r.status==='lean-refuted')throw Error('Prova e confutazione incompatibili');
      const key=via?(plain?'both':'memoryOnly'):plain?'directOnly':
        r.status==='lean-refuted'?'refuted':'unknown';
      counts[key]++;
      return key;
    });
    return {memory,direct,outcomes,counts};
  },{countermodels:true});
}
module.exports={pack,validate,replay,instantiate,compare};
if(require.main===module){
  const input=JSON.parse(fs.readFileSync(0,'utf8'));
  const output=process.argv.includes('--pack')?pack(input):
    (process.argv.includes('--compare')?compare:replay)(input.book,input.targets);
  console.log(JSON.stringify(output,null,2));
}
