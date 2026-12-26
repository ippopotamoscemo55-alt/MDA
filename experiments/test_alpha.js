'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {spawnSync} = require('node:child_process');
const {specialize} = require('./alpha');
const law = '(all A S (ex B S (same A B)))';
const cases = [
  [law,[['B','S']],['B']],
  [law,[['B','S'],['ZZB','O']],['(meet B ZZB)']],
  ['(all A S (all D S (ex U O (sub A (join D U)))))',[['U','C'],['D','S']],['D','U']],
  ['(all A S (all p X (ex H F (imp (in p A) (@member (sing p) H)))))',
   [['p','X'],['H','F']],['(join (sing p) (@union H))']],
  ['(all p X (eq p p))',[],[]]
];
test('Fresh variables preserve free occurrences and avoid a second collision', () => {
  assert.equal(specialize(...cases[0]).target,'(all B S (ex ZZB S (same B ZZB)))');
  assert.equal(specialize(...cases[1]).target,'(all B S (all ZZB O (ex ZZZZB S (same (meet B ZZB) ZZZZB))))');
  assert.match(specialize(...cases[2]).target,/sub D \(join U ZZU\)/);
  assert.match(specialize(...cases[3]).target,/in ZZp \(join \(sing p\) \(@union H\)\)/);
  assert.equal(specialize(...cases[4]).target,'(all Zp X (eq Zp Zp))');
});
test('Reject missing, ill-sorted, duplicated and excessive arguments', () => {
  for (const [ctx,terms] of [[[],['B']],[[['B','F']],['B']],[[['B','S'],['B','S']],['B']],[[['B','S']],['B','B']]]) {
    assert.throws(() => specialize(law,ctx,terms));
  }
});
if (process.env.MDA_ALPHA_LEAN) test('Lean checks generated transfers and rejects capture', () => {
  function run(input) {
    return spawnSync(process.env.MDA_ALPHA_LEAN,['-j1','--stdin'],{input,encoding:'utf8'});
  }
  for (const args of cases) {
    const r = run(specialize(...args).proof);
    assert.equal(r.status,0,r.stdout+r.stderr);
    assert.doesNotMatch(r.stdout,/sorryAx/);
  }
  const bad = run(specialize(...cases[0]).proof.replaceAll('same B ZZB','same ZZB ZZB')
    .replaceAll('.same (.var "B") (.var "ZZB")','.same (.var "ZZB") (.var "ZZB")'));
  assert.equal(bad.status,1,bad.stdout);
  assert.match(bad.stdout,/mismatch/);
});
