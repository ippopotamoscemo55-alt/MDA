'use strict';
const engine=require('./engine')(require('./spaces.json'));
const lab=require('./research')(engine,require('./checker')(engine));
const archive=require('./examples/campagna-T1.json');
function measure(config){
 const profiles=new Set(),spaces=new Set();
 let nodes=0,partial=0,used=0;
 for(const {row:r,used:cost} of lab.run(config)){
  if(!r){used=cost;continue}
  nodes++;
  if(r.conflict)throw Error('Disagreement');
  if(r.group!==null)profiles.add(r.bits);else partial++;
  for(const k of ['forward','back'])if(r.evidence[k]?.status==='confirmed')
   spaces.add(JSON.stringify(r[k].witness))
 }
 return [nodes,profiles.size,spaces.size,partial,used]
}
function benchmark(cases){
 const totals=[0,0,0,0,0],alt=totals.slice();
 let wins=0,losses=0;
 for(const config of cases){
  const a=measure(config),b=measure({...config,strategy:'profiles-v1'});
  a.forEach((v,i)=>{totals[i]+=v;alt[i]+=b[i]});
  wins+=Number(b[1]>a[1]);losses+=Number(b[1]<a[1])
 }
 return {cases:cases.length,columns:['nodes','profiles','witnessSpaces','partial','evaluationSteps'],baseline:totals,profiles:alt,wins,losses}
}
console.log(benchmark(archive.runs.map(j=>j.config)));
console.log(benchmark(require('./corpus.json').map(v=>({source:v.formula,goal:'',size:3,max:30,depth:3,structural:true,swap:true,domains:true,flip:true,reduction:'canonical-v1'}))));
