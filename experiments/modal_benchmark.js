'use strict';
// Fixed before implementing the solver. No outcome is used to decide inclusion.
function cases(){
  const rows=[];
  const add=(family,formula)=>rows.push({family,formula});
  const unary=(op,x)=>'('+op+' '+x+')';
  const binary=(op,x,y)=>'('+op+' '+x+' '+y+')';
  const wrap=(d,f)=>'(all A '+d+' (all B S '+f+'))';
  for(const d of ['S','O','C'])for(const bin of ['meet','join'])
    for(const op of ['int','cl'])for(const other of ['int','cl']){
      const l=binary(bin,'A',unary(op,unary(other,'B')));
      const r=unary(op,binary(bin,'A',unary(other,'B')));
      for(const [a,b] of [[l,r],[r,l]])add('local',wrap(d,binary('sub',a,b)));
    }
  for(const op of ['int','cl'])for(const other of ['int','cl'])
    for(const bin of ['meet','join']){
      const h=binary('sub',unary(op,'A'),'B');
      const l=unary(other,binary(bin,unary(op,'A'),'C'));
      const r=unary(other,binary(bin,'B','C'));
      for(const [a,b] of [[l,r],[r,l]])add('premise',wrap('S','(all C S '+binary('imp',h,binary('sub',a,b))+')'));
    }
  for(const bin of ['meet','join'])for(const op of ['cl','int'])
    for(const pred of ['open','closed']){
      const t=binary(bin,unary(op,'A'),unary(op,'B'));
      add('nature',wrap('S',unary(pred,t)));
    }
  for(const d of ['S','O','C'])for(const bin of ['meet','join']){
    const l=unary('neg',binary(bin,'A','B'));
    const r=binary(bin==='meet'?'join':'meet','(neg A)','(neg B)');
    add('duality',wrap(d,binary('same',unary('cl',l),unary('neg',unary('int',binary(bin,'A','B'))))));
    add('disjoint',wrap(d,binary('disj',unary('int',r),unary('cl',binary(bin,'A','B')))));
  }
  return rows;
}
module.exports={cases};
if(require.main===module){
  const rows=cases();
  const result=require('./verify_discovery').withVerifier(run=>
    run(rows.map(({formula:right})=>({left:'(all x X (eq x x))',right}))),{countermodels:true});
  console.log(JSON.stringify({rows,result}));
}
