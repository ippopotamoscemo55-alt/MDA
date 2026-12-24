'use strict';
// Observe Map reads/writes in a separate realm running only the repository engine.
// Formulas are data. Never evaluate text supplied by an experiment as JS.
const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const assert=require('node:assert/strict');
const spaces=require('../spaces.json');
let observing=false,table;
class ObservedMap extends Map {
 constructor(...args){super(...args);if(observing){assert.equal(table,null);table=this}}
 get(k){if(observing)assert.ok(super.has(k),'Read before a binding: '+k);return super.get(k)}
}
const context={Map:ObservedMap,module:{exports:{}}};
vm.runInNewContext(fs.readFileSync(path.join(__dirname,'../engine.js'),'utf8'),context);
const engine=context.module.exports(spaces);
const ordinary=require('../engine')(spaces);
const gen=require('../certificate')(engine,require('../checker')(engine));
const tests=[
 '(all x X (and (ex y X (eq y x)) (all y X (imp (eq x y) (eq y x)))))',
 '(ex x X (or (all y X (eq x y)) (ex y X (not (eq x y)))))',
 '(all x X (and (ex y O (in x y)) (all y C (imp (in x y) (in x y)))))',
 '(iff (all x X (eq x x)) (ex x S (open x)))',
 '(and (all x S (same x x)) (all x X (eq x x)))',
 '(or (ex x X (eq x x)) (ex y X (eq y y)))',
 '(imp (ex x X (not (eq x x))) (all y X (eq y y)))',
 '(not (all x X (ex y X (not (eq x y)))))',
 '(ex x F (and (ex y S (@member y x)) (all y X (in y (@union x)))))',
 '(all x X (iff (ex y S (in x y)) (ex y X (eq x y))))'
];
const code=['import Store','open MDA.Core','set_option maxRecDepth 8192',
 'def report (m : Space) (f : Formula) (limit : Nat) : IO Unit := do',
 '  for i in List.range (limit+2) do',
 '    let (t,r) := MDA.Store.run m f {} i',
 '    let val := match r with | some (b,k) => toString b ++ ":" ++ toString k | none => "?"',
 '    IO.println (val ++ ":" ++ toString (t["x"]?.getD 999) ++ ":" ++ toString (t["y"]?.getD 999))'];
const expected=[];
for(const [j,src] of tests.entries()){
 const tree=engine.validate(engine.parse(src));
 code.push('def f'+j+' : Formula := '+gen.syntax(tree),'example : f'+j+'.ok (fun _ => none) = true := by decide');
 for(const [k,m] of engine.models.slice(0,5).entries()){
  const full={left:3000000};
  const b=ordinary.decide(tree,ordinary.models[k],full),cost=3000000-full.left;
  code.push('#eval report ⟨'+m.X.length+',['+m.O.join(',')+']⟩ f'+j+' '+cost);
  for(let i=0;i<=cost+1;i++){
   table=null;observing=true;
   const budget={left:i};
   let result='?';
   try{
    const v=engine.decide(tree,m,budget);
    assert.equal(v,b);assert.equal(budget.left,i-cost);
    result=v+':'+budget.left;
   }catch(err){
    if(typeof err!=='symbol')throw err;
    assert.ok(i<cost);assert.equal(budget.left,-1)
   }finally{observing=false}
   assert.ok([...table.keys()].every(x=>x==='x'||x==='y'));
   expected.push([result,table.get('x')??999,table.get('y')??999].join(':'))
  }
 }
}
assert.throws(()=>engine.validate(engine.parse('(all x X (and (ex x X (eq x x)) (open (sing x))))')));
assert.throws(()=>engine.validate(engine.parse('(all x X (ex x S (open x)))')));
assert.throws(()=>engine.validate(engine.parse('(and (ex x X (eq x x)) (eq x x))')));
const dir=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'mda-store-'));
try{
 const file=path.join(dir,'StoreChecks.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=require('node:child_process').spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:90000});
 if(p.error)throw p.error;
 if(p.status!==0)throw Error((p.stdout+p.stderr).slice(0,650));
 const actual=p.stdout.trim().split(/\r?\n/);
 assert.equal(actual.length,expected.length);
 expected.forEach((v,i)=>assert.equal(actual[i],v,'Differing state at row '+i));
 console.log('Store:',expected.length,'matching states,',expected.filter(x=>x.startsWith('?')).length,'exhaustions')
}finally{fs.rmSync(dir,{recursive:true,force:true})}
