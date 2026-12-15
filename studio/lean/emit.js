'use strict';
// Trusted generator. The HTTP client supplies mathematical data only.
const fs=require('node:fs'),path=require('node:path');
const engine=require('../engine')(require('../spaces.json'));
const input=JSON.parse(fs.readFileSync(0,'utf8'));
const canonical=s=>engine.print(engine.validate(engine.parse(s)));
const single=['decision','path','gap'].includes(input.kind);
const left=single?null:canonical(input.left),right=single?null:canonical(input.right);
let code;
if(input.kind==='sample'){
 code=require('../certificate')(engine,null).sample(input)
}else if(input.kind==='gap'){
 const files={corpus:require('../corpus.json')};
 for(const name of ['Core','Separation','Cofinite','General','FiniteGap'])
  files[name]=fs.readFileSync(path.join(__dirname,name+'.lean'),'utf8');
 const hit=require('../gap')(engine,files).match(input.source);
 if(!hit)throw Error('Unsupported separation');
 code=hit.source()
}else if(input.kind==='path'){
 const proof=require('../certificate')(engine,require('../checker')(engine)).pathProof(input.sources);
 if(!proof)throw Error('Unsupported path');
 code=proof.source()
}else if(single){
 code=require('../certificate')(engine,require('../checker')(engine)).decision(input)
}else if(input.kind==='general'){
 const files={corpus:require('../corpus.json')};
 for(const name of ['Core','Separation','Cofinite','General'])
  files[name]=fs.readFileSync(path.join(__dirname,name+'.lean'),'utf8');
 code=require('../general')(engine,files,left,right);
 if(!code)throw Error('No matching theorem')
}else if(input.kind==='logic'){
 code=require('../cofinite').logic(engine,require('../checker')(engine),left,right);
 if(!code)throw Error('Not a tautology');
}else if(input.kind==='cofinite'){
 const hit=require('../cofinite')(engine).separate(left,right);
 if(!hit)throw Error('Unsupported or not refuted');
 code=fs.readFileSync(path.join(__dirname,'Cofinite.lean'),'utf8')+hit.proof;
}else if(input.kind==='finite'||input.kind==='transfer'){
 const w=input.witness;
 if(!Number.isInteger(w.n)||w.n<0||w.n>5||!Array.isArray(w.opens)||w.opens.length>32||
  w.opens.some(a=>!Array.isArray(a)||a.some(x=>!Number.isInteger(x)||x<0||x>=w.n)))throw Error('Invalid space');
 code=require('../certificate')(engine,require('../checker')(engine))[input.kind==='transfer'?'transfer':'certificate'](left,right,w)
}else throw Error('Unsupported');
process.stdout.write(code);
