'use strict';
// Optional local interface. Work is isolated from the HTTP event loop. There
// is no route for running uploaded code, reading arbitrary paths or opening a URL.
const {Worker,isMainThread,workerData,parentPort}=require('node:worker_threads');
const http=require('node:http'),path=require('node:path'),fs=require('node:fs');
const {randomBytes}=require('node:crypto');
const {settings}=require('./law_search');
const presets={extend:{extension:true},project:{projection:true},projectAll:{projection:true,extended:true},quick:{full:false},full:{full:true},
  three:{config:{arity:3,cycles:2,budget:64}}};
function job(input){
  if(typeof input==='string'&&Object.hasOwn(presets,input))return presets[input];
  if(input&&typeof input==='object'&&Object.hasOwn(input,'operators')){
    const cfg=settings(input);
    if(cfg.depth>3||cfg.cycles>12||cfg.budget>125)throw Error('Richiesta troppo grande');
    return {config:cfg};
  }
  throw Error('Configurazione non valida');
}
function serve({dir=process.cwd(),onReady=console.log,initial='quick'}={}){
  const token=randomBytes(24).toString('hex');
  const template=fs.readFileSync(path.join(__dirname,'desktop.html'),'utf8').replace('/*KEY*/',token);
  const completed=new Map();
  const state={active:false,phase:'Scegli una campagna.',reports:[],error:false};
  function start(options){
    if(state.active)return false;
    state.active=true;state.error=false;state.phase='Preparazione';
    const worker=new Worker(__filename,{workerData:{...options,dir}});
    worker.on('message',message=>{
      if(message.phase){
        console.log(message.phase);
        if(message.phase.startsWith('Fase'))state.phase=message.phase;
      }
      if(message.out){
        const id=randomBytes(12).toString('hex');
        completed.set(id,path.join(message.out,'index.html'));
        state.reports.unshift({id,name:path.basename(message.out)});
        state.phase='Campagna conclusa';
      }
    });
    worker.on('error',err=>{
      console.error(err);
      state.error=true;
      state.phase='Verifica interrotta. Controlla che Lean 4.19.0 sia disponibile. I dettagli sono nel terminale.';
    });
    worker.on('exit',code=>{
      state.active=false;
      if(code&&!state.error){state.error=true;state.phase='Verifica interrotta.'}
    });
    return true;
  }
  const server=http.createServer(async(req,res)=>{
    const address='127.0.0.1:'+server.address().port;
    function send(code,body='',type='text/plain'){
      res.writeHead(code,{'Content-Type':type+'; charset=utf-8','Cache-Control':'no-store',
        'X-Frame-Options':'DENY','X-Content-Type-Options':'nosniff','Referrer-Policy':'no-referrer',
        'Content-Security-Policy':"default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'"});
      res.end(body);
    }
    if(req.headers.host!==address)return send(403);
    if(req.method==='GET'&&req.url==='/')return send(200,template,'text/html');
    if(req.method==='GET'&&req.url.startsWith('/report/')){
      const file=completed.get(req.url.slice(8));
      if(!file)return send(404);
      try{return send(200,fs.readFileSync(file),'text/html')}catch{return send(404)}
    }
    if(req.headers['x-mda']!==token)return send(403);
    if(req.method==='GET'&&req.url==='/status')return send(200,JSON.stringify(state),'application/json');
    if(req.method!=='POST'||req.url!=='/run')return send(404);
    if(req.headers.origin!=='http://'+address||req.headers['content-type']!=='application/json')return send(403);
    if(state.active)return send(409);
    try{
      let body='';
      for await(const part of req){
        if(body.length+part.length>2048)return send(413);
        body+=part.toString('utf8');
      }
      const options=job(JSON.parse(body));
      return send(start(options)?202:409);
    }catch{return send(400)}
  });
  server.listen(0,'127.0.0.1',()=>{
    onReady('http://127.0.0.1:'+server.address().port);
    if(initial)start(job(initial));
  });
  return server;
}
module.exports={serve,job};
if(!isMainThread&&parentPort&&workerData?.dir){
  const out=require(workerData.extension?'./extension_lab':workerData.projection?'./projection_lab':'./lab').run({...workerData,notify:phase=>parentPort.postMessage({phase})});
  parentPort.postMessage({out});
}else if(require.main===module){
  serve({initial:process.argv.includes('--extend')?'extend':process.argv.includes('--project')?'project':process.argv.includes('--idle')?null:process.argv.includes('--full')?'full':'quick'});
}
