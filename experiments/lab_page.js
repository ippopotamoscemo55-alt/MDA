'use strict';
const fs=require('node:fs'),path=require('node:path');
const read=f=>fs.readFileSync(path.resolve(__dirname,f),'utf8');
function render(a,b,c){
  const mods=['../studio/engine','./modal','./law_search','./autonomy','./concepts','./concept_order'];
  const bundle=mods.map(name=>'registry['+JSON.stringify(name)+']=(module,require)=>{\n'+read(name+'.js')+'\n};').join('\n');
  const data=JSON.stringify([a,b,c]).replaceAll('<','\\u003c');
  return read('lab.html').replace('/*SOURCES*/',()=>bundle)
    .replace('/*MODELS*/',()=>read('../studio/spaces.json')).replace('/*REPORT*/',()=>data);
}
module.exports={render};
