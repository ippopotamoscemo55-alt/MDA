'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {queue,choose,resume}=require('./continua');
test('prefer unexplored statements and stop before repeating a campaign',()=>{
  const jobs=queue(),done=new Set(),known=new Map();
  assert.equal(new Set(jobs.map(x=>x.key)).size,15);
  for(let i=0;i<=jobs.length;i++){
    const j=choose(jobs,done,known);
    if(!j)break;
    assert.ok(!done.has(j.key)&&j.expected>0);
    j.forecast.forEach(x=>known.set(x.right,true));done.add(j.key);
  }
  assert.ok(done.size>1);
  assert.equal(choose(jobs,done,known),undefined);
});
test('partial output is ignored and a modified record is rejected',()=>{
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'mda-queue-'));
  try{
    const out=fs.mkdtempSync(path.join(root,'MDA-ricerca-'));
    fs.writeFileSync(path.join(out,'leggi.json'),'{}');
    fs.writeFileSync(path.join(out,'completata.json.tmp'),'interrotto');
    assert.equal(resume(root,[]).done.size,0);
    fs.writeFileSync(path.join(out,'completata.json'),'{}');
    assert.throws(()=>resume(root,[]),/modificato/);
  }finally{fs.rmSync(root,{recursive:true,force:true})}
});
