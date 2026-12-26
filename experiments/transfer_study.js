'use strict';
// The grammar is fixed independently of the notebook. Use every eligible
// parent with >=2 finite survivors, including parents that yielded no rule.
const {instance}=require('./induction');
function targets(survey){
  const out=[];
  for(const f of survey.families.filter(f=>f.passing.length>=2)){
    for(const op of ['int','cl']){
      const x=[op,'A'],y=[op,'B'];
      for(const t of [['neg',x],['join',x,['neg',y]],['meet',x,['neg',y]],
        ['meet',x,[op,['neg','B']]],['join',x,[op,['neg','B']]]]){
        out.push(instance(f.source,t));
      }
    }
  }
  const seen=new Set(survey.families.flatMap(f=>[f.source,...f.variants]));
  return [...new Set(out)].filter(x=>!seen.has(x));
}
module.exports={targets};
if(require.main===module){
  const {survey,book}=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
  const all=targets(survey);
  const seen=new Set(survey.families.flatMap(f=>[f.source,...f.variants]));
  if(all.some(t=>seen.has(t)))throw Error('Obiettivi sovrapposti');
  const result=require('./memory').compare(book,all);
  console.log(JSON.stringify(result,null,2));
}
