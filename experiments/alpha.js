'use strict';
// Generate a conditional Lean certificate. The premise still needs a proof.
const e = require('../studio/engine')([]);
const {syntax} = require('../studio/certificate')(e);
const {leanTerm} = require('./instances');
const quote = JSON.stringify;
function name(x) {
  if (typeof x !== 'string' || !/^[A-Za-z][A-Za-z0-9_]*$/.test(x)) throw Error('Nome non valido');
  return x;
}
function specialize(source, ctx, terms) {
  let body = e.validate(e.parse(source));
  if (e.print(body) !== source) throw Error('Premessa non canonica');
  const wrap = tree => ctx.reduceRight((p,[x,d]) => ['all',name(x),d,p],tree);
  const vars = new Map();
  for (const text of terms) {
    if (body[0] !== 'all' || body[2] !== 'S') throw Error('Atteso un universale S');
    const t = e.parse(text);
    e.validate(wrap(['open',t]));
    vars.set(name(body[1]),t);
    body = body[3];
  }
  const pad = 'Z'.repeat(1 + Math.max(0,...ctx.map(([x]) => name(x).length)));
  function visit(t) {
    if (typeof t === 'string') return vars.get(t) ?? pad + name(t);
    const [op,x,d,b] = t;
    if (op === 'all' || op === 'ex') return [op,pad + name(x),d,visit(b)];
    return [op,...t.slice(1).map(visit)];
  }
  const q = visit(body);
  const target = e.print(e.validate(wrap(q)));
  const mapping = [...vars].reverse().map(([x,t]) => '('+quote(x)+', '+leanTerm(t)+')');
  const scope = ctx.map(([x,d]) => '('+quote(x)+', .'+d+')');
  const env = ctx.reduce((a,[x,d],i) => '(extend '+a+' '+quote(x)+' .'+d+' v'+i+')','(initial X)');
  const proof = [
    'import Alpha','open MDA.Core MDA.General','universe u',
    'def premise : Formula := '+syntax(e.parse(source)),
    'def conclusion : Formula := '+syntax(wrap(q)),
    'set_option maxHeartbeats 4200000 in',
    'theorem transferLaw : premise.text = '+quote(source)+' ∧ conclusion.text = '+quote(target)+' ∧',
    '    ∀ {X : Type u} (s : MDA.Space X), satisfies s premise → satisfies s conclusion := by',
    '  refine ⟨rfl, rfl, ?_⟩','  intro X s law','  refine ⟨by decide, ?_⟩',
    ...(ctx.length ? ['  intro '+ctx.map((_,i) => 'v'+i+' _').join(' ')] : []),
    '  exact MDA.Alpha.sound s ['+scope.join(', ')+'] ['+mapping.join(', ')+']',
    '    '+syntax(body)+' '+syntax(q)+' '+env+' rfl law',
    '#print axioms transferLaw',''
  ].join('\n');
  return {source,target,proof};
}
module.exports = {specialize};
