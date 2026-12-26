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
test('after old presets run out, skip visited pairs and deepen only when necessary',()=>{
  const {nextPage}=require('./continua'),cache=new Map();
  const first=nextPage(new Set(),cache);
  assert.equal(first.count,1048);
  const old=new Set(queue().flatMap(j=>require('./autonomy').explore(j.config).history.map(s=>s.pair.id)));
  const next=nextPage(old,cache);
  assert.ok(next.count>0&&next.count<first.count);
  assert.ok(next.frontier.pairs.every(p=>!old.has(p.id)));
  const id=next.frontier.pairs.shift().id;
  assert.equal(nextPage(old,cache).count,next.count);
  old.add(id);
  assert.equal(nextPage(old,cache).count,next.count-1);
  const visited=new Set(first.frontier.pairs.map(p=>p.id));
  const deep=nextPage(visited,cache);
  assert.equal(deep.config.depth,4);
  assert.equal(deep.count,42172-1048);
  for(const p of deep.frontier.pairs)visited.add(p.id);
  assert.equal(nextPage(visited,cache),undefined);
});
