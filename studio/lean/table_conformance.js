'use strict';
// Compare the production neighbourhood tables to the Lean open-list model.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const engine=require('../engine')(require('../spaces.json'));
const code=['import NeighborhoodFold','open MDA.Core',
 'def report (m : Space) (ns : Array Nat) : IO Unit := do',
 '  let interior := (m.domain .S).map m.inside',
 '  let unions := if m.n ≤ 3 then (m.domain .F).map (fun f => Term.val m (fun _ => f) (.unionF "f")) else []',
 '  IO.println (toString (m.valid && MDA.NeighborhoodFold.check m (fun i => ns[i]?.getD 0)) ++ ":" ++ toString m.full ++ ":" ++ toString (m.domain .C) ++ ":" ++ toString interior ++ ":" ++ toString unions)'];
const expected=[];
let subsets=0,families=0;
for(const m of engine.models){
 code.push('#eval report ⟨'+m.X.length+',['+m.O.join(',')+']⟩ #['+m.m.join(',')+']');
 expected.push([true,m.full,m.C,m.interior,m.unions||[]]);
 subsets+=m.S.length;
 families+=m.F?.length||0;
}
const dir=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'mda-tables-'));
try{
 const file=path.join(dir,'NeighborhoodFold.lean');
 fs.writeFileSync(file,code.join('\n'));
 const p=require('node:child_process').spawnSync(process.env.LEAN||'lean',[file],{encoding:'utf8',timeout:90000,maxBuffer:4*1024*1024});
 if(p.error)throw p.error;
 if(p.status!==0)throw Error((p.stdout+p.stderr).slice(0,600));
 const rows=p.stdout.trim().split(/\r?\n/);
 assert.equal(rows.length,expected.length);
 rows.forEach((s,i)=>assert.deepEqual(s.split(':').map(x=>JSON.parse(x)),expected[i],'Model '+i));
 console.log('NeighborhoodFold:',rows.length,'valid models,',subsets,'interiors,',families,'unions')
}finally{fs.rmSync(dir,{recursive:true,force:true})}
