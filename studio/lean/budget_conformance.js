'use strict';
// Run after Store.olean has been built by verify_all.py.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const engine=require('../engine')(require('../spaces.json'));
const gen=require('../certificate')(engine,require('../checker')(engine));
const cases=require('../corpus.json').map(v=>engine.validate(engine.parse(v.formula)));
const extra=[
 '(all A S (same (neg (neg A)) A))',
 '(all A S (same (cl A) (neg (int (neg A)))))',
 '(all A S (iff (open A) (same A (int A))))',
 '(all A S (all x X (iff (in x A) (sub (sing x) A))))',
 '(and (all x X (eq x x)) (ex x X (eq x x)))',
 '(or (ex x X (eq x x)) (all A S (open A)))',
 '(imp (ex x X (not (eq x x))) (all A S (open A)))'
].map(s=>engine.validate(engine.parse(s)));
const code=['import Store','open MDA.Core MDA.Budget','set_option maxRecDepth 8192',
 'def matchesBudget (m : Space) (f : Formula) (b : Bool) (n : Nat) : Bool :=',
 '  let p := MDA.Budget.compile m (fun _ => 0) f',
 '  let impl := MDA.Store.run m f {}',
 '  let same := fun fuel expected => execute p fuel == expected && (impl fuel).2 == expected',
 '  same n (some (b,0)) && same (n-1) none && same (n+1) (some (b,1))'];
cases.concat(extra).forEach((f,i)=>code.push('def f'+i+' : Formula := '+gen.syntax(f)));
let count=0,groups=0;
for(const m of engine.models){
 if(m.X.length>3&&![2,m.S.length].includes(m.O.length))continue;
 const profile=m.X.length<=3;
 groups++;
 const checks=(profile?cases:extra).map((f,i)=>{
  if(!profile)i+=cases.length;
  const fuel={left:3000000},b=engine.decide(f,m,fuel),n=3000000-fuel.left;
  assert.ok(n>0);
  for(const left of [0,1]){
   const budget={left:n+left};
   assert.equal(engine.decide(f,m,budget),b);
   assert.equal(budget.left,left)
  }
  const short={left:n-1};
  assert.throws(()=>engine.decide(f,m,short),e=>typeof e==='symbol'&&short.left===-1);
  count++;
  return 'matchesBudget ⟨'+m.X.length+', ['+m.O.join(',')+']⟩ f'+i+' '+b+' '+n
 });
 code.push('#eval IO.println (if ['+checks.join(',\n  ')+'].all id then "ok" else "mismatch")')
}
const dir=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'mda-budget-'));
try{
 const file=path.join(dir,'Visits.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=require('node:child_process').spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:90000});
 if(p.error)throw p.error;
 if(p.status!==0)throw Error((p.stdout+p.stderr).slice(0,600));
 assert.equal(p.stdout.trim().split(/\r?\n/).filter(s=>s==='ok').length,groups);
 console.log('Budget:',count,'evaluations matched at cost-1, cost, cost+1')
}finally{fs.rmSync(dir,{recursive:true,force:true})}
