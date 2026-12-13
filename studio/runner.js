const fs=require('node:fs');
const engine=require('./engine.js')(require('./spaces.json'));
const app=require('./research.js')(engine,require('./checker.js')(engine));
const src=fs.readFileSync(0,'utf8');
try{
 for(const step of app.run(JSON.parse(src)))console.log(JSON.stringify(step));
}catch(e){console.log(JSON.stringify({error:e.message}));process.exitCode=1}
