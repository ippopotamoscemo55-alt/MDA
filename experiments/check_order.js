'use strict';
const fs=require('node:fs'),path=require('node:path');
const assert=require('node:assert/strict');
const {saturate,emit,questions}=require('./order');
const {withVerifier}=require('./verify_discovery');
const {words,arcs,matrix,covers}=saturate();
assert.equal(fs.readFileSync(path.resolve(__dirname,'../studio/lean/OperatorOrder.lean'),'utf8'),emit());
assert.equal(arcs.length,46);
assert.equal(fs.readFileSync(path.resolve(__dirname,'../docs/ORDINE_OPERATORI.md'),'utf8'),require('./order_report')());
assert.equal(covers.length,16);
withVerifier(run=>{
  const r=run(questions());
  assert.equal(r.results.length,196);
  for(const [i,x] of r.results.entries()){
    const a=Math.floor(i/words.length),b=i%words.length;
    const edge=matrix[a][b];
    if(edge===null)assert.equal(x.status,'lean-refuted',JSON.stringify(x));
    else{
      assert.equal(x.status,'lean-verified',JSON.stringify(x));
      assert.equal(x.proof.edge,edge);
    }
  }
  console.log('196 ordered pairs checked: 46 proofs (14 reflexive), 150 refutations');
},{countermodels:true});
