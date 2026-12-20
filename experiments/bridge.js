'use strict';
// Generate point-set characterizations without access to the target AST.
// A finite profile can eliminate an equivalence but never establish it.
const e=require('../studio/engine')(require('../studio/spaces.json'));
const checker=require('../studio/checker')(e);
const {withVerifier}=require('./verify_discovery');
function* candidates(){
  const qs=['all','ex'];
  for(const x of qs)for(const d of ['O','C','S'])for(const u of qs)for(const y of qs)
    for(const a of ['(in x U)','(not (in x U))'])for(const b of ['(in y U)','(not (in y U))'])
      for(const op of ['imp','iff','and','or'])
        yield '('+x+' x X ('+u+' U '+d+' ('+op+' '+a+' ('+y+' y X '+b+'))))';
}
function screen(target,forms) {
  const tests=e.models.filter(m=>m.X.length<=3).map(m=>{
    const witness={n:m.X.length,opens:m.O.map(o=>m.X.filter(x=>o & (1<<x)))};
    const value=checker.arena(witness);
    return {witness,value,expected:value(target,{left:3000000})};
  });
  const retained=[],rejected=[],unresolved=[];
  for(const f of forms){
    e.validate(e.parse(f));
    let separated=false,unknown=false;
    for(const [index,t] of tests.entries()){
      let actual;
      try{actual=t.value(f,{left:3000000})}
      catch(err){if(err.message!=='Budget di ricontrollo esaurito')throw err;unknown=true;continue}
      if(actual!==t.expected){
        const [left,right]=actual?[f,target]:[target,f];
        const verified=checker.check(left,right,t.witness,{left:6000000});
        if(verified.status!=='confirmed'){unknown=true;continue}
        rejected.push({f,index,direction:actual?'candidate-to-target':'target-to-candidate'});
        separated=true;
        break;
      }
    }
    if(!separated)(unknown?unresolved:retained).push(f);
  }
  return {retained,rejected,unresolved,witnesses:tests.map(t=>t.witness)};
}
function discover(target){
  const search=screen(target,candidates());
  const pairs=search.retained.flatMap(f=>[{left:target,right:f},{left:f,right:target}]);
  const report=withVerifier(run=>run(pairs));
  const equivalent=search.retained.filter((_,i)=>[0,1].every(j=>
    report.results[2*i+j].status==='lean-verified'));
  return {target,search,equivalent,report};
}
module.exports={candidates,screen,discover};
if(require.main===module){
  const target=require('../studio/corpus.json').find(c=>c.id==='COVER_ONE').formula;
  console.log(JSON.stringify(discover(target),null,2));
}
