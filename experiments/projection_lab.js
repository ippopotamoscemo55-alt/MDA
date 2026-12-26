'use strict';
const fs=require('node:fs'),path=require('node:path');
const assert=require('node:assert/strict');
const hash=s=>require('node:crypto').createHash('sha256').update(s).digest('hex');
const {campaign,learn,tasks,quotient,classify,guard}=require('./abduction');
const {emit,synthesis,obstruction}=require('./modal_lean');
const {solve}=require('./modal');
const prefix='import Projection\n'+require('./modal_lean').header;
const reports=['evidence','limits','laws'];
function archive(dir,data){
  const out=fs.mkdtempSync(path.join(dir,'MDA-ricerca-'));
  const lean=path.join(out,'lean');
  fs.mkdirSync(lean);
  for(const name of reports){
    const r=data[name];
    for(const [f,digest] of Object.entries(r.dependencies)){
      const src=fs.readFileSync(path.join(__dirname,'../studio/lean',f));
      assert.equal(hash(src),digest);
      fs.writeFileSync(path.join(lean,f),src);
    }
    for(const [digest,src] of Object.entries(r.sources)){
      assert.equal(hash(src),digest);
      fs.writeFileSync(path.join(lean,'Batch'+digest+'.lean'),src);
    }
    delete r.sources;
  }
  fs.writeFileSync(path.join(out,'proiezioni.json'),JSON.stringify(data,null,2));
  audit(out);
  fs.writeFileSync(path.join(out,'index.html'),require('./projection_page')(data));
  return out;
}
function audit(dir){
  // Replay proposal generation, never execute a Lean script from the archive.
  const data=JSON.parse(fs.readFileSync(path.join(dir,'proiezioni.json'),'utf8'));
  const read=file=>fs.readFileSync(path.join(dir,'lean',file));
  assert.equal(data.format,'MDA-PROJECTION/1');
  const agenda=tasks(),answers={},seen=new Set(),pending=new Map();
  assert.equal(data.available,agenda.length);
  assert.ok(data.items.length>0&&data.items.length<=agenda.length);
  const expected={limits:[],laws:[],evidence:[]},tests=new Set();
  for(const [i,item] of data.items.entries()){
    const replay=learn(agenda[i]);
    for(const step of replay.trace)if(step.status==='model')tests.add(step.forward);
    if(replay.plan){
      replay.positive=expected.laws.push(replay.plan)-1;
      replay.plan.drops.forEach(x=>tests.add(x));
    }else if(replay.stop==='pool'){
      const pair=quotient(replay.t,solve(replay.trace.at(-1).forward).witness);
      if(pair)replay.negative=expected.limits.push(pair)-1;
    }
    replay.outcome=classify(data,replay);
    assert.deepEqual(item,replay);
    answers[item.outcome]=(answers[item.outcome]||0)+1;
  }
  expected.evidence=[...tests];
  for(const name of reports){
    const report=data[name];
    assert.match(report.version,/^Lean \(version 4\.19\.0,/);
    assert.deepEqual(Object.keys(report.dependencies).sort(),
      ['Cofinite','Core','Discovery','General','Modal','Projection','Separation'].map(s=>s+'.lean'));
    for(const [file,digest] of Object.entries(report.dependencies)){
      assert.equal(hash(read(file)),digest);
      assert.equal(hash(fs.readFileSync(path.join(__dirname,'../studio/lean',file))),digest);
    }
    assert.equal(report.results.length,expected[name].length);
    for(const [i,r] of report.results.entries()){
      if(['unverified','unsupported','limit'].includes(r.status))continue;
      const make={limits:obstruction,laws:r.proof?.retry?require('./modal_lean').retrySynthesis:synthesis,evidence:emit}[name];
      const q=make(expected[name][i],r.index);
      assert.equal(r.status,({limits:'lean-inexpressible',laws:'lean-verified',evidence:'lean-refuted'})[name]);
      assert.equal(q.right,r.right);
      assert.deepEqual(q.proof,r.proof);
      assert.deepEqual(q.witness,r.witness);
      assert.ok(r.axioms.every(x=>['propext','Quot.sound','Classical.choice'].includes(x)));
      assert.match(r.batch,/^[a-f0-9]{64}$/);assert.ok(Number.isInteger(r.index)&&r.index>=0&&r.index<12);
      if(!pending.has(r.batch))pending.set(r.batch,[]);
      pending.get(r.batch)[r.index]=q.source;
      seen.add(name+' '+r.right);
    }
  }
  for(const [digest,src] of pending){
    const text=prefix+src.join('\n')+'\n';
    assert.equal(hash(text),digest);
    assert.equal(read('Batch'+digest+'.lean').toString(),text);
  }
  return {answers,certificates:seen.size,batches:pending.size};
}
function run({dir=process.cwd(),notify=console.log,extended=false}={}){
  notify('Fase 1 · Genero le domande e imparo dai controesempi');
  const data=campaign({limit:extended?60:7,notify});
  const out=archive(dir,data);
  notify('Rapporto pronto in '+path.join(out,'index.html'));
  return out;
}
module.exports={run,archive,audit};
if(require.main===module){
  const i=process.argv.indexOf('--audit');
  if(i>=0)console.log(audit(process.argv[i+1]));
  else run({extended:process.argv.includes('--full')});
}
