'use strict';
const assert=require('node:assert/strict');
const {agenda}=require('./extension');
const a=agenda();
require('./modal_verify').withModal(run=>{
  const ok=a.rows.map(r=>r.choice);
  const twist={...ok[0],claim:ok[1].claim};
  const source=a.graph.paths[0],bad={...source,claim:a.graph.rejections[0].claim};
  const wrong={...a.graph.rejections[0],opens:[]};
  for(const [f,x] of [['extensions',twist],['transports',bad],['finiteArrows',wrong]])
    assert.equal(run[f]([x]).results[0].status,'unverified');
  console.log('Tre certificati alterati respinti');
},{projection:true,transfer:true});
