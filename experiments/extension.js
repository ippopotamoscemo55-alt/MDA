'use strict';
// Learn a guarded quantifier from a failed projection. No list of target laws.
const e=require('../studio/engine')([]);
const {tasks,learn,quotient,guard}=require('./abduction');
const {substitute}=require('./law_search');
const {solve}=require('./modal');
const show=e.print,all=(v,d,t)=>['all',v,d,t],outer=t=>all('A','S',t);
const implies=(ps,t)=>ps.length?['imp',ps.reduceRight((b,a)=>['and',a,b]),t]:t;
const count=t=>typeof t==='string'?0:1+t.slice(1).reduce((s,x)=>s+count(x),0);
function canon(t){
  if(typeof t==='string')return t;
  const [op,...rest]=t,args=rest.map(canon);
  if(['join','meet'].includes(op)&&show(args[0])>show(args[1]))args.reverse();
  return [op,...args];
}
function prune(t){
  if(typeof t==='string')return [t];
  const [op,x,y]=t,L=prune(x),R=y?prune(y):[];
  const values=L.concat(R,y?L.flatMap(a=>R.map(b=>canon([op,a,b]))):L.map(a=>[op,a]));
  return [...new Map(values.map(a=>[show(a),a])).values()];
}
function seeds(){
  const out=[];
  for(const [id,q] of tasks().entries()){
    const item=learn(q);
    if(item.stop!=='pool')continue;
    const witness=solve(item.trace.at(-1).forward).witness;
    const pair=quotient(q.t,witness);
    if(pair)out.push({id:id+1,pair});
  }
  return out;
}
function holds(w,t,d){
  const n=w.successors.length,mask=(1<<n)-1;
  const a=w.valuations.reduce((v,k,i)=>v|((k&1)<<i),0);
  const I=x=>w.successors.reduce((v,row,i)=>row.every(j=>x&(1<<j))?v|(1<<i):v,0);
  function val(z,b){
    if(z==='A')return a;if(z==='B')return b;
    const x=val(z[1],b);
    switch(z[0]){
      case 'int':return I(x);
      case 'neg':return mask^x;
      case 'cl':return mask^I(mask^x);
      case 'join':return x|val(z[2],b);
      case 'meet':return x&val(z[2],b);
      default:throw Error('Operazione');
    }
  }
  const tests=[],fail=[];
  for(let b=0;b<=mask;b++){
    if(d==='O'&&I(b)!==b||d==='C'&&I(mask^b)!==(mask^b))continue;
    tests.push(b);
    if(val(t[1],b)&~val(t[2],b))fail.push(b);
  }
  return {tests,fail};
}
const modes={O:'int',C:'cl'};
const fillers=['A',['neg','A'],['meet','A',['neg','A']],['join','A',['neg','A']],['int','A'],['cl','A']];
function search({id,pair}){
  const {t,large,small}=pair,stats={proposals:0,separated:0,necessary:0,sufficient:0};
  const laws=[],clauses=[];
  // Necessity of each additional unary guard must have its own substitution.
  for(const pred of [['open','A'],['closed','A']]){
    for(const arg of fillers){
      const reason=show(outer(implies([substitute(t,['A',arg])],pred)));
      if(solve(reason).status==='proof'){clauses.push({pred,arg,reason});break}
    }
  }
  const old=show(outer(all('B','S',t)));
  for(const l of prune(t[1]))for(const r of prune(t[2])){
    const body=['sub',l,r],text=show(body);
    if(count(body)>=count(t)||!text.includes('A')||!text.includes('B'))continue;
    for(const [d,op] of Object.entries(modes)){
      stats.proposals++;
      const big=holds(large,body,d),tiny=holds(small,body,d);
      if(!big.fail.length||tiny.fail.length)continue;
      stats.separated++;
      const restrict=show(outer(all('B',d,implies([t],body))));
      if(solve(restrict).status!=='proof')continue;
      stats.necessary++;
      const test=all('B',d,body),instance=substitute(body,['A',[op,'B']]);
      for(const h of [null,...clauses]){
        const recover=guard(t,h?[h.pred,instance]:[instance]);
        if(solve(recover).status!=='proof')continue;
        stats.sufficient++;
        const claim=show(outer(['iff',all('B','S',t),h?['and',h.pred,test]:test]));
        laws.push({old,claim,t,d,body,h,restrict,recover,big,tiny,cost:count(body)});
        break;
      }
    }
  }
  laws.sort((x,y)=>x.cost-y.cost||Number(!!x.h)-Number(!!y.h)||x.claim.length-y.claim.length);
  return {id,pair,stats,choice:laws[0]??null,alternatives:laws.slice(1).map(l=>l.claim)};
}
function relate(x,y){
  const answers=[];
  for(const a of ['A',['neg','A']])for(const b of ['B',['neg','B']]){
    const f=substitute(y,[a,b]);
    const forward=guard(f,[x]),back=guard(x,[f]);
    if(solve(forward).status==='proof'&&solve(back).status==='proof')
      answers.push({claim:show(outer(['iff',all('B','S',x),all('B','S',f)])),forward,back,a,b});
  }
  return answers;
}
module.exports={seeds,search,relate,holds,prune};

// A theory is a universal Horn clause over two arbitrary regions. Transfer
// a theorem by synthesizing a pair of terms that witnesses one instantiation.
function sentence(q){
  return outer(all('B','S',implies(q.ps,q.goal)));
}
function transfer(from,to,terms){
  const checks=to.ps,prove=t=>guard(t,checks);
  const known=new Map();
  function valid(text){
    if(!known.has(text))known.set(text,solve(text).status==='proof');
    return known.get(text);
  }
  for(const a of terms)for(const b of terms){
    if(a===b)continue;
    const sub=x=>substitute(x,[a,b]);
    const needs=from.ps.map(x=>prove(sub(x)));
    if(!needs.every(valid))continue;
    const finish=guard(to.goal,[...checks,sub(from.goal)]);
    if(valid(finish))return {terms:[a,b],needs,finish};
  }
}
function compare(left,right,termsL,termsR=termsL){
  const forward=transfer(left,right,termsL);
  if(!forward)return;
  const back=transfer(right,left,termsR);
  if(back)return {left,right,forward,back,claim:show(['iff',sentence(left),sentence(right)])};
}
function lift(c){
  if(!c.h)return;
  return {ps:[c.h.pred,[c.d==='O'?'open':'closed','B']],goal:c.body};
}
function parts(tree){
  const terms=[];
  function walk(t){
    if(typeof t==='string')return;
    if(['cl','int','neg','join','meet'].includes(t[0]))terms.push(t);
    t.slice(1).forEach(walk);
  }
  walk(tree);
  return terms;
}
function alphabet(q){
  const xs=['A','B',...parts(q.goal),...q.ps.flatMap(parts)];
  const ts=[...xs,...xs.map(x=>['neg',x])];
  return [...new Map(ts.map(x=>[show(x),x])).values()].sort((a,b)=>count(a)-count(b));
}
function generalize(c){
  const source=lift(c);
  if(!source)return;
  const candidates=[],results=[];
  for(const x of ['A',['cl','A']])for(const y of ['B',['cl','B']])
    if(typeof x==='string'||typeof y==='string')candidates.push(['disj',x,y]);
  const goal=['disj',['cl','A'],['cl','B']];
  for(const length of [0,1,2,3])for(const ids of require('./abduction').subsets(candidates.length,length)){
    const target={ps:ids.map(i=>candidates[i]),goal};
    const plan=compare(source,target,alphabet(target),alphabet(source));
    results.push({ids,found:!!plan});
    if(plan)return {plan,results};
  }
  return {results};
}
module.exports.compare=compare;
module.exports.generalize=generalize;
module.exports.lift=lift;
module.exports.sentence=sentence;
module.exports.alphabet=alphabet;
function hierarchy(theory){
  const engine=require('../studio/engine')(require('../studio/spaces.json'));
  const d=['disj','A','B'];
  const vertices=[[d],...theory.ps.map(t=>[t]),theory.ps,
    [d,['open','A']],[d,['open','A'],['open','B']]].map(ps=>({ps,goal:theory.goal}));
  const models=engine.models.filter(m=>m.X.length<=4).sort((a,b)=>a.X.length-b.X.length);
  const vectors=vertices.map(q=>models.map(m=>engine.decide(sentence(q),m,{left:100000})));
  const paths=[],rejections=[],unknown=[];
  for(const [i,l] of vertices.entries())for(const [j,r] of vertices.entries()){
    if(i===j)continue;
    const k=models.findIndex((_,k)=>vectors[i][k]&&!vectors[j][k]);
    const claim=show(['imp',sentence(l),sentence(r)]);
    if(k>=0){
      const m=models[k];
      rejections.push({i,j,claim,n:m.X.length,opens:m.O});
    }else{
      const forward=transfer(l,r,alphabet(r));
      if(forward)paths.push({i,j,left:l,right:r,forward,claim});
      else unknown.push({i,j,claim});
    }
  }
  return {vertices,paths,rejections,unknown,sample:models.length};
}
module.exports.hierarchy=hierarchy;
function agenda(){
  const rows=seeds().map(search),bridges=[],families=new Map();
  for(const row of rows){
    if(!row.choice?.h)continue;
    const g=generalize(row.choice);
    row.candidates=g.results;
    if(!g.plan)continue;
    const theory=g.plan.right;
    row.normal=bridges.push(g.plan)-1;
    const original={ps:[row.choice.h.pred],goal:row.choice.t};
    const straight=compare(original,theory,alphabet(theory),alphabet(original));
    if(straight)row.direct=bridges.push(straight)-1;
    families.set(show(sentence(theory)),theory);
  }
  const graph=families.size===1?hierarchy([...families.values()][0]):null;
  return {rows,bridges,graph};
}
module.exports.agenda=agenda;
