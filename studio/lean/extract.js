// Traduce automaticamente in Lean le funzioni di engine.js usate da `decide`.
// Uso: node extract.js [engine.js] > DecideJs.lean
// Il sottoinsieme ammesso è chiuso: ogni costrutto fuori elenco interrompe la
// traduzione con un errore, così una modifica del motore non passa inosservata.
'use strict';
const fs = require('fs');
const path = require('path');
const acorn = (() => {
  for (const p of [process.env.ACORN, 'acorn', path.join(__dirname, 'node_modules/acorn')]) {
    if (!p) continue;
    try { return require(p); } catch (_) {}
  }
  throw new Error('acorn non trovato: npm install acorn oppure ACORN=percorso');
})();

const file = process.argv[2] || path.join(__dirname, '..', 'engine.js');
const source = fs.readFileSync(file, 'utf8');
const ast = acorn.parse(source, { ecmaVersion: 2022, sourceType: 'script' });

function bad(node, what) {
  const line = source.slice(0, node.start).split('\n').length;
  throw new Error(`engine.js:${line}: ${what} fuori dal sottoinsieme (${node.type})`);
}

const str = s => JSON.stringify(s);
const leanStr = s => '"' + s.replace(/\\/g, '\\\\').replace(/"/g, '\\"') + '"';
const id = name => 'j_' + name;

// Contesto: variabili locali, oggetti speciali (Map dell'ambiente, budget),
// funzioni ricorsive e parametri catturati.
class Ctx {
  constructor(parent = null) { this.parent = parent; this.vars = new Map(); }
  child() { return new Ctx(this); }
  set(name, kind) { this.vars.set(name, kind); }
  get(name) { return this.vars.has(name) ? this.vars.get(name) : this.parent?.get(name); }
}

function expr(n, cx) {
  switch (n.type) {
    case 'Literal':
      if (typeof n.value === 'string') return `lit (.str ${leanStr(n.value)})`;
      if (typeof n.value === 'boolean') return `lit (.bool ${n.value})`;
      if (Number.isInteger(n.value) && n.value >= 0) return `lit (.num ${n.value})`;
      if (n.value === null) return 'lit .null';
      return bad(n, 'letterale');
    case 'Identifier': {
      if (n.name === 'undefined') return 'lit .undef';
      const k = cx.get(n.name);
      if (k === 'value') return `pure ${id(n.name)}`;
      return bad(n, `identificatore ${n.name}`);
    }
    case 'UnaryExpression':
      if (n.operator === '!') return `notE (${expr(n.argument, cx)})`;
      if (n.operator === '~') return `unE bnot (${expr(n.argument, cx)})`;
      if (n.operator === 'typeof') return `typeofE (${expr(n.argument, cx)})`;
      return bad(n, 'operatore ' + n.operator);
    case 'UpdateExpression':
      if (n.operator === '--' && n.prefix && n.argument.type === 'MemberExpression' &&
          !n.argument.computed && cx.get(n.argument.object.name) === 'budget' &&
          n.argument.property.name === 'left') return 'decLeftE';
      return bad(n, 'aggiornamento');
    case 'BinaryExpression': {
      const a = expr(n.left, cx), b = expr(n.right, cx);
      const op = { '===': 'eqE', '!==': 'neE', '<': 'ltE' }[n.operator];
      if (op) return `${op} (${a}) (${b})`;
      const bit = { '&': 'band', '|': 'bor', '^': 'bxor', '<<': 'shl' }[n.operator];
      if (bit) return `binE ${bit} (${a}) (${b})`;
      return bad(n, 'operatore ' + n.operator);
    }
    case 'LogicalExpression': {
      const op = { '&&': 'andE', '||': 'orE' }[n.operator];
      if (!op) return bad(n, 'operatore ' + n.operator);
      return `${op} (${expr(n.left, cx)}) (${expr(n.right, cx)})`;
    }
    case 'MemberExpression': {
      const key = n.computed ? expr(n.property, cx) : `lit (.str ${leanStr(n.property.name)})`;
      return `getE (${expr(n.object, cx)}) (${key})`;
    }
    case 'ArrayExpression':
      return `arrE [${n.elements.map(e => expr(e, cx)).join(', ')}]`;
    case 'CallExpression': return call(n, cx);
    default: return bad(n, 'espressione');
  }
}

function call(n, cx) {
  const args = n.arguments.map(a => expr(a, cx));
  const c = n.callee;
  if (c.type === 'Identifier') {
    const k = cx.get(c.name);
    if (k && k.fn) {
      if (args.length !== k.arity) bad(n, 'arità');
      // Argomenti valutati da sinistra a destra, poi la chiamata.
      const names = args.map((_, i) => `_c${n.start}_${i}`);
      return args.reduceRight((acc, a, i) => `(${a}) >>= fun ${names[i]} => ${acc}`,
        `${k.call} ${names.join(' ')}`);
    }
    if (c.name === 'Boolean' && args.length === 1) return `boolE (${args[0]})`;
    if (c.name === 'fail') return 'throwE .fail';
    return bad(n, 'chiamata a ' + c.name);
  }
  if (c.type === 'MemberExpression' && !c.computed) {
    const m = c.property.name;
    if (c.object.type === 'Identifier' && cx.get(c.object.name) === 'map') {
      if (m === 'get' && args.length === 1) return `mapGetE (${args[0]})`;
      if (m === 'set' && args.length === 2) return `mapSetE (${args[0]}) (${args[1]})`;
    }
    if (c.object.type === 'Identifier' && c.object.name === 'Array' && m === 'isArray' && args.length === 1)
      return `isArrayE (${args[0]})`;
    if (m === 'includes' && args.length === 1) return `includesE (${expr(c.object, cx)}) (${args[0]})`;
  }
  return bad(n, 'chiamata');
}

// Un blocco diventa una catena di Stmt; le dichiarazioni avvolgono il resto.
function block(stmts, cx) {
  if (stmts.length === 0) return 'skip';
  const [s, ...rest] = stmts;
  if (s.type === 'VariableDeclaration') {
    if (s.declarations.length !== 1) bad(s, 'dichiarazione multipla');
    const d = s.declarations[0];
    if (d.init && d.init.type === 'NewExpression' && d.init.callee.name === 'Map' && d.init.arguments.length === 0) {
      const inner = cx.child(); inner.set(d.id.name, 'map');
      return `seq (resetEnv *> skip) (${block(rest, inner)})`;
    }
    if (s.kind === 'let' && assigned(rest, d.id.name)) bad(s, 'let riassegnata');
    const inner = cx.child();
    if (d.id.type === 'Identifier') {
      inner.set(d.id.name, 'value');
      return `letS (${expr(d.init, cx)}) fun ${id(d.id.name)} => ${block(rest, inner)}`;
    }
    if (d.id.type === 'ArrayPattern') {
      const tmp = '_arr' + d.start;
      d.id.elements.forEach(e => { if (!e || e.type !== 'Identifier') bad(d, 'destrutturazione'); inner.set(e.name, 'value'); });
      let out = block(rest, inner);
      for (let i = d.id.elements.length - 1; i >= 0; i--)
        out = `letS (nth ${tmp} ${i}) fun ${id(d.id.elements[i].name)} => ${out}`;
      return `letS (${expr(d.init, cx)}) fun ${tmp} => ${out}`;
    }
    return bad(d, 'dichiarazione');
  }
  if (s.type === 'FunctionDeclaration') {
    // Funzione annidata ricorsiva: diventa una def separata con carburante.
    const inner = cx.child();
    inner.set(s.id.name, { fn: true, arity: s.params.length, call: nested(s, cx) });
    return block(rest, inner);
  }
  const head = stmt(s, cx);
  return rest.length ? `seq (${head}) (${block(rest, cx)})` : head;
}

function assigned(stmts, name) {
  let found = false;
  const walk = n => {
    if (!n || typeof n !== 'object') return;
    if ((n.type === 'AssignmentExpression' && n.left.name === name) ||
        (n.type === 'UpdateExpression' && n.argument.name === name)) found = true;
    for (const k in n) if (k !== 'parent') { const v = n[k]; Array.isArray(v) ? v.forEach(walk) : walk(v); }
  };
  stmts.forEach(walk);
  return found;
}

function stmt(s, cx) {
  switch (s.type) {
    case 'BlockStatement': return block(s.body, cx.child());
    case 'ReturnStatement': return `ret (${s.argument ? expr(s.argument, cx) : 'lit .undef'})`;
    case 'ThrowStatement':
      if (s.argument.type === 'Identifier' && s.argument.name === 'LIMIT') return 'throwE .limit';
      return bad(s, 'throw');
    case 'ExpressionStatement':
      if (s.expression.type === 'CallExpression' && s.expression.callee.name === 'fail') return 'throwE .fail';
      return `exprS (${expr(s.expression, cx)})`;
    case 'IfStatement':
      return `ifS (${expr(s.test, cx)}) (${stmt(s.consequent, cx)}) (${s.alternate ? stmt(s.alternate, cx) : 'skip'})`;
    case 'ForOfStatement': {
      const d = s.left;
      if (d.type !== 'VariableDeclaration' || d.kind !== 'const' || d.declarations[0].id.type !== 'Identifier') bad(s, 'for-of');
      const name = d.declarations[0].id.name;
      return `letS (${expr(s.right, cx)}) fun _xs => forOf _xs (${lift(s, name, cx)})`;
    }
    case 'SwitchStatement': {
      const cases = s.cases, dflt = cases.findIndex(c => !c.test);
      if (dflt !== -1 && dflt !== cases.length - 1) bad(s, 'default non finale');
      const items = cases.filter(c => c.test).map(c => `(${expr(c.test, cx)}, ${block(c.consequent, cx.child())})`);
      const d = dflt === -1 ? 'skip' : block(cases[dflt].consequent, cx.child());
      return `switchS (${expr(s.discriminant, cx)}) [${items.join(',\n    ')}] (${d})`;
    }
    default: return bad(s, 'istruzione');
  }
}

// Definizioni emesse, in ordine di dipendenza.
const defs = [];
let current = 'top';

function nested(fn, outer) {
  const captured = [...captures(outer)];
  const name = fn.id.name;
  const call = `${name} ${captured.map(id).join(' ')} fuel`;
  const cx = outer.child();
  cx.set(name, { fn: true, rec: true, arity: fn.params.length, call });
  current = name;
  fn.params.forEach(p => cx.set(p.name, 'value'));
  const params = fn.params.map(p => id(p.name)).join(' ');
  const caps = captured.map(c => `(${id(c)} : Val)`).join(' ');
  defs.push(`def ${name} ${caps} : Nat → ${fn.params.map(() => 'Val → ').join('')}M Val\n` +
    `  | 0, ${fn.params.map(() => '_').join(', ')} => throwE .fuel\n` +
    `  | fuel + 1, ${params.split(' ').join(', ')} =>\n    body (${block(fn.body.body, cx)})`);
  return `${name} ${captured.map(id).join(' ')} fuel`;
}

// Il corpo di un ciclo diventa una definizione separata (lambda lifting): le
// variabili locali libere e le funzioni ricorsive sono parametri espliciti.
let lifted = 0;
function lift(loop, name, cx) {
  const free = [], recs = [];
  const seen = new Set([name]);
  const walk = n => {
    if (!n || typeof n !== 'object') return;
    if (n.type === 'Identifier' && !seen.has(n.name)) {
      const k = cx.get(n.name);
      if (k === 'value') { seen.add(n.name); free.push(n.name); }
      else if (k && k.fn && k.rec) { seen.add(n.name); recs.push(n.name); }
    }
    for (const key in n) if (key !== 'parent') { const v = n[key]; Array.isArray(v) ? v.forEach(walk) : walk(v); }
  };
  walk(loop.body);
  const def = `${current}_for${++lifted}`;
  const inner = new Ctx();
  free.forEach(v => inner.set(v, 'value'));
  inner.set(name, 'value');
  recs.forEach(r => inner.set(r, { fn: true, arity: cx.get(r).arity, call: `rec_${r}` }));
  // Le funzioni non ricorsive (quant) restano visibili.
  // Le funzioni non ricorsive (quant) e gli oggetti di stato (Map, budget) restano visibili.
  for (let c = cx; c; c = c.parent) for (const [k, v] of c.vars)
    if (((v && v.fn && !v.rec) || v === 'map' || v === 'budget') && !inner.get(k)) inner.set(k, v);
  const params = [...recs.map(r => `(rec_${r} : ${'Val → '.repeat(cx.get(r).arity)}M Val)`),
    ...free.map(v => `(${id(v)} : Val)`), `(${id(name)} : Val)`];
  defs.push(`def ${def} ${params.join(' ')} : Stmt :=\n  ${stmt(loop.body, inner)}`);
  const args = [...recs.map(r => `(${cx.get(r).call})`), ...free.map(id)];
  return `${def} ${args.join(' ')}`;
}

function captures(cx) {
  const out = new Set();
  for (let c = cx; c; c = c.parent) for (const [k, v] of c.vars) if (v === 'value' && !c.top) out.add(k);
  return out;
}

const top = new Ctx(); top.top = true;
const wanted = process.env.MDA_EXTRACT || 'quant,decide';
const nodes = new Map();
const scopes = [ast.body];
for (const s of ast.body) if (s.type === 'FunctionDeclaration') scopes.push(s.body.body);
for (const s of scopes.flat()) {
  if (s.type === 'FunctionDeclaration') nodes.set(s.id.name, s);
  if (s.type === 'VariableDeclaration' && s.declarations.length === 1 && s.declarations[0].id.type === 'Identifier')
    nodes.set(s.declarations[0].id.name, s.declarations[0]);
}
for (const name of wanted.split(',')) {
  const n = nodes.get(name);
  if (!n) throw new Error('funzione assente: ' + name);
  if (n.type === 'VariableDeclarator') {
    const f = n.init;
    if (f.type !== 'ArrowFunctionExpression' || f.body.type === 'BlockStatement') bad(f, 'funzione freccia');
    const cx = top.child(); f.params.forEach(p => cx.set(p.name, 'value'));
    defs.push(`def ${name} ${f.params.map(p => `(${id(p.name)} : Val)`).join(' ')} : M Val :=\n  ${expr(f.body, cx)}`);
    top.set(name, { fn: true, arity: f.params.length, call: name });
  } else {
    const cx = top.child();
    n.params.forEach(p => cx.set(p.name, p.name === 'budget' ? 'budget' : 'value'));
    const params = n.params.filter(p => p.name !== 'budget');
    const text = block(n.body.body, cx);
    defs.push(`def ${name} (fuel : Nat) ${params.map(p => `(${id(p.name)} : Val)`).join(' ')} : M Val :=\n  body (${text})`);
    top.set(name, { fn: true, arity: n.params.length, call: `${name} fuel` });
  }
}

const sha = require('crypto').createHash('sha256').update(source).digest('hex');
process.stdout.write(`-- Generato da extract.js: non modificare a mano.
-- Sorgente: engine.js, sha256 ${sha}
import JsLib
namespace MDA.DecideJs
open MDA.Js

${defs.join('\n\n')}

#print axioms decide

end MDA.DecideJs
`);
