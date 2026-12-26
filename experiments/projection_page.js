'use strict';
const fs=require('node:fs'),path=require('node:path');
module.exports=data=>{
  const items=data.items.map((it,i)=>{
    const cert=it.plan?data.laws.results[it.positive]:data.limits.results[it.negative];
    const trace=it.trace.map(t=>{
      const result=data.evidence.results.find(r=>r.right===t.forward);
      return {...t,batch:result?.batch,index:result?.index,witness:result?.witness};
    });
    const drops=it.plan?.drops.map(x=>data.evidence.results.find(r=>r.right===x)?.witness);
    return {...it,i,trace,drops,batch:cert?.batch,index:cert?.index,proof:cert?.proof};
  });
  return fs.readFileSync(path.join(__dirname,'projection.html'),'utf8').replace('/*DATA*/',()=>JSON.stringify(items).replaceAll('<','\\u003c'));
};
