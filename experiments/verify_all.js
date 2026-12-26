'use strict';
// Run separately from the historical extraction suite so that discovery
// checks can also be used without building the JavaScript interpreter.
const {execFileSync}=require('node:child_process');
const fs=require('node:fs');
const run=args=>execFileSync(process.execPath,args,{cwd:__dirname,stdio:'inherit'});
run(['--test',...fs.readdirSync(__dirname).filter(n=>/^test_.*\.js$/.test(n)).sort()]);
for(const script of ['check_discovery.js','check_repair.js','check_abstract.js','check_corpus.js','check_memory.js','check_operators.js','check_order.js','check_network.js','check_autopilot.js','check_feedback.js','check_induction.js','check_modal.js','check_projection.js','check_extension.js','check_instances.js'])run([script]);
