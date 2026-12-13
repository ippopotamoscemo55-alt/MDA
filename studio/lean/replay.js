'use strict';
// Reconstruct certificates from a local MDA-NET/1 export. No input is executed.
const fs=require('node:fs'),path=require('node:path');
const engine=require('../engine.js')(require('../spaces.json'));
const checker=require('../checker.js')(engine);
const writer=require('../certificate.js')(engine,checker);
const src=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const dest=process.argv[3];
if(src.format!=='MDA-NET/1'||!Array.isArray(src.runs)||!dest)throw Error('Use: node replay.js archive.json NEW_DIRECTORY');
fs.mkdirSync(dest,{recursive:false});
let num=0;
const index=[];
for(const [i,job] of src.runs.entries()){
 const spec=engine.compile(job.config);
 const goal=engine.print(engine.concrete(spec.goal,spec.gens));
 for(const [k,row] of job.rows.entries()){
  for(const key of ['forward','back']){
   const witness=row[key]?.witness;
   if(!witness)continue;
   const args=key==='forward'?[row.formula,goal]:[goal,row.formula];
   const content=writer.certificate(...args,witness);
   const name='Case'+String(++num).padStart(3,'0')+'.lean';
   fs.writeFileSync(path.join(dest,name),content,{flag:'wx'});
   index.push({name,run:i,row:k,direction:key});
  }
 }
}
fs.writeFileSync(path.join(dest,'index.json'),JSON.stringify(index,null,2));
console.log(num+' certificates generated');
