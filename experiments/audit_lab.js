'use strict';
// An integrity check on the local archive. It never executes stored programs
// and is not a replacement for rerunning the prover from the grammar.
const fs=require('node:fs'),path=require('node:path');
const assert=require('node:assert/strict');
const hash=data=>require('node:crypto').createHash('sha256').update(data).digest('hex');
function audit(dir){
  const read=name=>fs.readFileSync(path.join(dir,name));
  const json=name=>JSON.parse(read(name+'.json'));
  const a=json('leggi'),rows=[a],texts=new Set(),batches=new Map(),counts={};
  if(a.config.arity===2){
    const b=json('concetti'),c=json('rete');
    rows.push(b.formal,b.bridges,c.formal);
    if(c.derived)rows.push(c.derived);
    for(const [i,t] of b.plans.entries())assert.equal(t.plan.claim,b.formal.results[i].right);
    for(const link of c.links){
      const f=c.formal.results[link.proof],r=c.formal.results[link.back];
      assert.equal(f.status,'lean-verified');
      if(link.relation==='strict')assert.equal(r.status,'lean-refuted');
      assert.equal(c.questions[link.proof].i,c.questions[link.back].j);
      assert.equal(c.questions[link.proof].j,c.questions[link.back].i);
    }
    for(const q of c.paths??[]){
      const result=c.derived.results[q.proof];
      assert.equal(result.status,'lean-verified');
      assert.deepEqual(result.proof.dependencies,q.path.map(k=>c.formal.results[k].right));
      assert.ok(q.path.every(k=>c.formal.results[k].status==='lean-verified'));
    }
  }
  for(const row of rows){
    for(const [f,digest] of Object.entries(row.dependencies??{})){
      assert.match(f,/^[A-Za-z]+\.lean$/);
      assert.equal(hash(read('lean/'+f)),digest);
    }
    for(const t of row.results??row.evidence){
      counts[t.status]=(counts[t.status]??0)+1;
      texts.add(t.right);
      if(!['lean-verified','lean-refuted'].includes(t.status))continue;
      assert.match(t.batch,/^[a-f0-9]{64}$/);
      if(!batches.has(t.batch)){
        const buf=read('lean/Batch'+t.batch+'.lean');
        assert.equal(hash(buf),t.batch);
        batches.set(t.batch,buf.toString());
      }
      const source=batches.get(t.batch);
      assert.ok(Number.isInteger(t.index)&&t.index>=0);
      assert.ok(source.includes('theorem result'+t.index+' : conclusion.text = '+JSON.stringify(t.right)+' ∧'));
      assert.ok(t.axioms.every(x=>['propext','Quot.sound','Classical.choice'].includes(x)));
    }
  }
  return {counts,distinct:texts.size,batches:batches.size};
}
module.exports=audit;
if(require.main===module)console.log(audit(process.argv[2]));
