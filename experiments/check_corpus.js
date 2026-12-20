'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const corpus=require('../studio/corpus.json');
const {discover}=require('./bridge');
const {withVerifier}=require('./verify_discovery');
const audit=require('./corpus_audit')(true);
const {createHash}=require('node:crypto');
for(const r of audit.report.results){
  const source=audit.report.sources[r.batch];
  assert.equal(createHash('sha256').update(source).digest('hex'),r.batch);
  assert.ok(source.includes('theorem result'+r.index+' '));
}
const cover=corpus.find(c=>c.id==='COVER_ONE').formula;
assert.equal(audit.summary['lean-verified'].length,22);
assert.equal(audit.summary['lean-refuted'].length,27);
assert.equal(audit.report.results.filter(r=>r.witness?.opens).length,26);
assert.equal(audit.report.results[corpus.findIndex(c=>c.id==='LCONN')].witness.kind,'convergent-sequence');
assert.equal(require('./audit_report')(audit),
  fs.readFileSync(path.resolve(__dirname,'../docs/AUDIT_UNIVERSALITA.md'),'utf8'));
console.log('Corpus: 22 universal, 26 finite refutations, 1 infinite refutation');
const {search,equivalent,report}=discover(cover);
assert.equal(search.rejected.length,376);
assert.equal(search.unresolved.length,0);
assert.equal(equivalent.length,8);
assert.equal(report.results.length,16);
assert.ok(report.results.every(r=>!r.universal&&r.status==='lean-verified'));
console.log('Cover: 384 candidates, 376 separated, 8 equivalents proved in both directions');
withVerifier(run=>{
  const [nonempty]=run([{left:'(ex z X (eq z z))',right:cover}]).results;
  assert.equal(nonempty.status,'lean-refuted');
  assert.equal(nonempty.witness.n,2);
},{countermodels:true});
