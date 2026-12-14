'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const e=require('./engine')(require('./spaces.json'));
const lab=require('./research')(e,require('./checker')(e));
const tree=s=>e.validate(e.parse(s));
const base={size:3,max:100,depth:1,structural:true,domains:true,flip:true,swap:true};
test('Canonical keys retain scope, reduce symmetry and preserve historical mode',()=>{
 const key=s=>e.key(tree(s));
 assert.equal(key('(all x X (not (not (eq x x))))'),key('(all y X (eq y y))'));
 assert.notEqual(key('(all x X (ex y X (eq x y)))'),key('(all x X (ex y X (eq y y)))'));
 const c={...base,source:'(all A S (disj (cl A) A))',rules:'sym: (disj $a $b) => (disj $b $a)',structural:false,domains:false,flip:false};
 assert.equal([...e.run(c)].length,3);
 assert.equal([...e.run({...c,reduction:'canonical-v1'})].length,2);
});
test('Polarities for disjointness, antecedent, mixed context and empty X',()=>{
 function effect(s,path,op){
  return [...e.options(tree(s),path,new Map())].find(m=>m.after===op).effect;
 }
 assert.equal(effect('(all A S (disj A A))','0.3.1','(cl A)'),'strengthen');
 assert.equal(effect('(all A S (imp (disj A A) (open A)))','0.3.1.1','(cl A)'),'weaken');
 assert.equal(effect('(all A S (same A A))','0.3.1','(cl A)'),'unknown');
 assert.equal(effect('(all x X (eq x x))','0','(ex x X (eq x x))'),'unknown');
});
test('Check predicted directions for all first moves on all guided formulas',()=>{
 const formulas=require('./corpus.json');
 let checks=0;
 for(const {formula:source,area} of formulas){
  const events=[...e.run({...base,source,max:250,size:area==='Famiglie'?2:3})];
  assert.equal(events.at(-1).cut,false);
  for(const {row} of events.slice(1,-1)){
   const direction=row.transformation.effect;
   if(direction==='unknown')continue;
   const check=direction==='strengthen'?row.forward:row.back;
   assert.equal(check.status,'bounded',JSON.stringify(row.transformation));checks++;
  }
 }
 assert.ok(checks>100);console.log(checks+' directed moves checked');
});
test('M9 requires two individually insufficient hypotheses and nonvacuous support',()=>{
 const row={formula:'(all x X (eq x x))',bits:'11110',count:4,evidence:{forward:{status:'confirmed'}}};
 const a={title:'a',bits:'11101',h:'(all U O (closed U))'},b={title:'b',bits:'11011',h:'(all A S (open A))'};
 assert.equal(lab.pairs(row,'11000',[a,b])[0].keep,2);
 assert.equal(lab.pairs(row,'11000',[a,{...b,bits:'11001'}]).length,0);
});
test('Comparison exposes the finite T1/discrete coincidence',()=>{
 const t1='(all x X (closed (sing x)))';
 assert.equal(lab.compare(t1,[['Discrete','(all A S (open A))']])[0].status,'coincident');
});
test('Derived notation is typed and expands without free variables',()=>{
 const corpus=require('./corpus.json');
 assert.equal(new Set(corpus.map(v=>v.id)).size,corpus.length);
 for(const {formula} of corpus)assert.doesNotMatch(e.print(tree(formula)),/@(?!member|union)/);
 assert.throws(()=>tree('(all x X (@clopen x))'));
 assert.throws(()=>tree('(all A S (@limit A))'));
 assert.throws(()=>tree('(all A S (@nbd x A))'));
 assert.deepEqual(tree('(all x X (@isolated x))'),tree('(all x X (open (sing x)))'));
});
