const MDA=require("./engine.js");
const fs=require('node:fs');
const src=fs.readFileSync(0,'utf8');
try{
 const engine=MDA(require('./spaces.json'));
 for(const step of engine.run(JSON.parse(src)))console.log(JSON.stringify(step));
}catch(e){console.log(JSON.stringify({error:e.message}));process.exitCode=1}
