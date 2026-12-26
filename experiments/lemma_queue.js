'use strict';
// Each node is a closed implication. Only split at the outermost connective.
// Under every valuation (P or Q) -> (R and S) iff all four cross implications.
const engine = require('../studio/engine')(require('../studio/spaces.json'));
const checker = require('../studio/checker')(engine);
const {alphaKey} = require('../studio/research')(engine, checker);
const parse = x => engine.validate(engine.parse(x));
const models = [...engine.models].sort((a,b) => a.X.length-b.X.length);

function leaves(t, op) {
  return t[0] === op ? [...leaves(t[1],op), ...leaves(t[2],op)] : [t];
}

function solve(left, right, size, exact, domain) {
  if (exact) {
    const verdict = require('./point_types').decide(left,right);
    if (verdict) return verdict;
  }
  const proof = checker.propositional(left,right);
  if (proof) return {status:'proved', rule:'truth-table', ...proof};
  const bounded = domain?.decide(left,right,size);
  if (bounded) return bounded;
  const a = parse(left), b = parse(right);
  let checked = 0, skipped = 0;
  for (const m of models) {
    if (m.X.length > size) break;
    const fuel = {left:3000000};
    let fails;
    try {
      fails = engine.decide(a,m,fuel) && !engine.decide(b,m,fuel);
    } catch (error) { if (typeof error !== 'symbol') throw error; skipped++; continue; }
    checked++;
    if (!fails) continue;
    const witness = {n:m.X.length, opens:m.O.map(mask=>m.X.filter(x=>mask & (1<<x)))};
    const evidence = checker.check(left,right,witness);
    return {status:evidence.status === 'confirmed' ? 'refuted' : 'review',
      checked,skipped,witness,evidence};
  }
  return {status:'open',checked,skipped};
}

function run({questions,budget,size=3,policy='fifo',exact=false}, evaluate=solve) {
  if (typeof exact!=='boolean' || !Array.isArray(questions) || !Number.isSafeInteger(budget) || budget<0 ||
      !Number.isInteger(size) || size<0 || size>5 || !['reuse','fifo'].includes(policy))
    throw Error('Configurazione non valida');
  const domain = exact ? require('./cardinality')(engine,checker) : null;
  const index = new Map(), nodes = [], trace = [];
  const roots = questions.map(({left,right},id)=>{
    const from = leaves(parse(left),'or'), to = leaves(parse(right),'and');
    const deps = new Set();
    for (const a of from) for (const b of to) {
      const key = JSON.stringify([alphaKey(a),alphaKey(b)]);
      if (!index.has(key)) {
        index.set(key,nodes.length);
        nodes.push({left:engine.print(a),right:engine.print(b),users:[],status:'pending'});
      }
      deps.add(index.get(key));
    }
    for (const d of deps) nodes[d].users.push(id);
    return {left,right,deps:[...deps],status:'open'};
  });
  while (trace.length < budget) {
    let pick, score = 0;
    for (const [i,n] of nodes.entries()) {
      if (n.status !== 'pending') continue;
      const live = n.users.filter(j=>roots[j].status==='open').length;
      if (live > score) {
        pick=i; score=live;
        if (policy==='fifo') break;
      }
    }
    if (!score) break;
    const n = nodes[pick];
    Object.assign(n,evaluate(n.left,n.right,size,exact,domain));
    trace.push({node:pick,live:score});
    for (const j of n.users) {
      const root = roots[j];
      if (root.status!=='open') continue;
      if (n.status==='refuted') {
        // Replay on the actual parent, even for alpha-renamed occurrences.
        const evidence = n.world?.kind==='cofinite-N'
          ? {status:require('./point_types').replay(root.left,root.right,n.world)?'confirmed':'unchecked',
             method:'symbolic-support'}
          : checker.check(root.left,root.right,n.world?.witness ?? n.witness);
        Object.assign(root,{status:evidence.status==='confirmed'?'refuted':'review',
          source:pick,evidence});
      } else if (root.deps.every(d=>nodes[d].status==='proved')) {
        root.status='proved';
        root.rule='or-left/and-right';
      }
    }
  }
  const resolved = roots.filter(r=>['proved','refuted'].includes(r.status)).length;
  return {policy,size,exact,budget,resolved,trace,roots,nodes,
    ...(domain?{cardinality:{lemmas:domain.lemmas,stats:domain.stats}}:{})};
}
// Only exact textual repeats within a process. Do not retain cardinality
// results: these carry dependencies on the current symbolic context.
function session(reuse=true) {
  const cache=new Map();
  const stats={computed:0,hits:0,scans:0};
  function evaluate(left,right,size,exact,domain) {
    const key=JSON.stringify([size,left,right]);
    if(reuse && !exact && cache.has(key)) {
      stats.hits++;
      return structuredClone(cache.get(key));
    }
    const result=solve(left,right,size,exact,domain);
    stats.computed++;
    stats.scans+=(result.checked??0)+(result.skipped??0);
    if(reuse && !exact)cache.set(key,structuredClone(result));
    return result;
  }
  return {run:input=>run(input,evaluate),stats:()=>({...stats})};
}
module.exports = input=>run(input);
module.exports.session=session;
if (require.main===module) {
  const input = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
  console.log(JSON.stringify(run(input),null,2));
}
