'use strict';
// Ask whether each concrete corpus entry holds on *every* topological space.
// Refuted properties remain valid definitions. Check both direct and reverse
// directions for pairs requested separately in --lean mode of network.js.
const corpus=require('../studio/corpus.json');
const {withVerifier}=require('./verify_discovery');
const top='(all x X (eq x x))';
function inspect(exportSources=false){
  const report=withVerifier(run=>run(corpus.map(({formula})=>({left:top,right:formula}))),{countermodels:true,exportSources});
  const summary={};
  for(const [i,r] of report.results.entries()){
    if(r.status==='lean-verified'&&!r.universal)throw Error('Premessa inattesa');
    (summary[r.status]??=[]).push(corpus[i].id);
  }
  return {summary,report};
}
module.exports=inspect;
if(require.main===module)console.log(JSON.stringify(inspect(process.argv.includes('--sources')),null,2));
