'use strict';
const assert=require('node:assert/strict');
const {withVerifier}=require('./verify_discovery');
const corpus=require('../studio/corpus.json');
const {formulas:f}=require('./network_example.json');
const top='(all x X (eq x x))';
const q=(left,right)=>({left,right});
const laws=corpus.filter(x=>['CL_MON','CL_EXT','CL_ADD','CL_ID','CL_ZERO','INT_ID','INT_SUB','INT_MON','INT_MEET','INT_FULL','DUAL','NBD','ADH','FRON','EXT_OP','ISOL','DER','ADH_EXT','CLOPEN','OPEN_UNION','COVER_DEF','BASE_CRITERION'].includes(x.id)).map(c=>q(top,c.formula));
assert.equal(laws.length,22);
const seeds=[q(f[5],f[4]),q(f[4],'(all A C (open A))'),q('(all U C (open U))',f[4]),
  q('(all A S (closed A))','(all A S (open A))'),q(f[0],'(all B S (closed B))')];
const terms=['A','(neg A)','(join A B)','(meet (cl A) (int B))','(neg (meet A B))'];
const wrap=(body)=>'(all A S (all B S '+body+'))';
const variations=terms.flatMap(t=>[
  '(same (int (int '+t+')) (int '+t+'))',
  '(same (cl (cl '+t+')) (cl '+t+'))',
  '(sub (int '+t+') (cl '+t+'))',
  '(same (neg (join '+t+' B)) (meet (neg '+t+') (neg B)))',
  '(closed (meet (cl '+t+') (neg (int B))))',
  '(open (join (int '+t+') (neg (cl B))))'
].map(s=>q(top,wrap(s))));
function main(){
  withVerifier(run=>{
    function check(questions,n){
      const report=run(questions);
      for(const r of report.results)assert.equal(r.status,'lean-verified',JSON.stringify(r));
      assert.equal(report.results.length,n);
      console.log({verified:n,...report.stats});
      return report;
    }
    const first=check(laws,22);
    assert.ok(first.results.every(r=>r.universal));
    check(seeds,5);
    check(variations,30);
    first.results[0].status='altered';
    const again=check(laws.slice().reverse(),22);
    assert.equal(again.stats.reused,22);
    const bad=q(top,'(all A S (same (int A) (cl A)))');
    const good=q(top,'(all U O (all V O (open (meet U V))))');
    const changed=q(top,'(all A S (open A))');
    const mixed=run([bad,good,changed]);
    assert.deepEqual(mixed.results.map(x=>x.status),['unverified','lean-verified','unsupported']);
    assert.equal(mixed.stats.reused,0);
    console.log('Mixed batch isolated. No invalid entry accepted.');
  });
}
if(require.main===module)main();
module.exports={laws,seeds,variations};
