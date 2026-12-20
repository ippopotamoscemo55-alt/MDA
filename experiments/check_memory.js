'use strict';
const assert=require('node:assert/strict');
const {execFileSync}=require('node:child_process');
const path=require('node:path');
const a=require('./abstract_example.json'),b=require('./refine_example.json');
const invoke=(args,input)=>JSON.parse(execFileSync(process.execPath,[path.join(__dirname,'memory.js'),...args],
  {input:JSON.stringify(input),encoding:'utf8'}));
const book=invoke(['--pack'],[a.training,b.training]);
const targets=[...a.heldOut,...b.heldOut,'(all x X (eq x x))'];
book.status='lean-verified'; // must be ignored in a new process
const r=invoke([],{book,targets});
assert.deepEqual(r.targets.map(t=>t.status),
  ['lean-verified','lean-verified','open','lean-verified','open','open']);
console.log('Portable replay: 2 templates, 3 verified applications, 3 unclaimed targets');
