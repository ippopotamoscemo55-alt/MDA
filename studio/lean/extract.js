// Traduce automaticamente in Lean le funzioni di engine.js usate da `decide`, `validate` e `parse`.
// Uso: [MDA_EXTRACT=decide|validate|parse] node extract.js [engine.js] > DecideJs.lean|ValidateJs.lean|ParseJs.lean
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
      if (k === 'cell' || k === 'acell' || k === 'icell') return `cellE ${leanStr(n.name)}`;
      if (k && k.konst) return k.konst;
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
      if (n.operator === '++' && n.prefix && n.argument.type === 'Identifier' && cx.get(n.argument.name) === 'cell')
        return `incE ${leanStr(n.argument.name)}`;
      if (n.operator === '++' && !n.prefix && n.argument.type === 'Identifier' && cx.get(n.argument.name) === 'cell')
        return `postIncE ${leanStr(n.argument.name)}`;
      return bad(n, 'aggiornamento');
    case 'BinaryExpression': {
      const a = expr(n.left, cx), b = expr(n.right, cx);
      const op = { '===': 'eqE', '!==': 'neE', '<': 'ltE', '>': 'gtE', '+': 'addE' }[n.operator];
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
      // Indice di un ciclo for: accesso a un elemento di array o a un carattere di stringa.
      if (n.computed && n.property.type === 'Identifier' && cx.get(n.property.name) === 'icell')
        return `atE (${expr(n.object, cx)}) (${expr(n.property, cx)})`;
      if (!n.computed && n.object.type === 'Identifier' && cx.get(n.object.name) === 'budget') {
        if (n.property.name !== 'left') bad(n, 'campo del budget');
        return 'leftE';
      }
      const key = n.computed ? expr(n.property, cx) : `lit (.str ${leanStr(n.property.name)})`;
      return `getE (${expr(n.object, cx)}) (${key})`;
    }
    case 'ConditionalExpression':
      return `condE (${expr(n.test, cx)}) (${expr(n.consequent, cx)}) (${expr(n.alternate, cx)})`;
    case 'ObjectExpression':
      return `objE [${n.properties.map(p => {
        if (p.type !== 'Property' || p.computed || p.kind !== 'init' || p.method) bad(p, 'proprietà');
        const k = p.key.type === 'Identifier' ? p.key.name : typeof p.key.value === 'string' ? p.key.value : bad(p, 'chiave');
        return `(${leanStr(k)}, ${expr(p.value, cx)})`;
      }).join(', ')}]`;
    case 'NewExpression':
      if (n.callee.type === 'Identifier' && n.callee.name === 'Map' && n.arguments.length === 1 &&
          n.arguments[0].type === 'ArrayExpression')
        return `newMapArrE (${expr(n.arguments[0], cx)})`;
      if (n.callee.type === 'Identifier' && n.callee.name === 'Map' && n.arguments.length <= 1)
        return n.arguments.length ? `newMapE (some (${expr(n.arguments[0], cx)}))` : 'newMapE none';
      return bad(n, 'new');
    case 'ArrayExpression':
      if (n.elements.some(e => e && e.type === 'SpreadElement'))
        return `catE [${n.elements.map(e => e.type === 'SpreadElement' ? `(true, ${expr(e.argument, cx)})` : `(false, ${expr(e, cx)})`).join(', ')}]`;
      return `arrE [${n.elements.map(e => expr(e, cx)).join(', ')}]`;
    case 'CallExpression': return call(n, cx);
    case 'ArrowFunctionExpression': {
      // Valore funzione in una tabella costante: diventa un'etichetta e un caso di callFn.
      if (!lambdaSink || lambdaClosed) bad(n, 'funzione come valore');
      if (n.body.type === 'BlockStatement' || n.params.some(p => p.type !== 'Identifier')) bad(n, 'funzione come valore');
      const tag = '\u03bb' + lambdaSink + '.' + lambdas.length;
      const inner = top.child(); n.params.forEach(p => inner.set(p.name, 'value'));
      let b = expr(n.body, inner);
      for (let i = n.params.length - 1; i >= 0; i--) b = `nth _xs ${i} >>= fun ${id(n.params[i].name)} => ${b}`;
      lambdas.push(`  | .str ${leanStr(tag)} => ${b}`);
      return `lit (.str ${leanStr(tag)})`;
    }
    default: return bad(n, 'espressione');
  }
}

function call(n, cx) {
  const c = n.callee;
  if (c.type === 'Identifier' && cx.get(c.name) === 'value' && n.arguments.length === 1 &&
      n.arguments[0].type === 'SpreadElement') {
    // f(...xs) con f valore funzione: chiude la tabella delle funzioni.
    if (!lambdaClosed) {
      lambdaClosed = true;
      defs.push(`def callFn (f _xs : Val) : M Val :=\n  match f with\n${lambdas.join('\n')}\n  | _ => throwE .unsupported`);
    }
    return `spreadE callFn (pure ${id(c.name)}) (${expr(n.arguments[0].argument, cx)})`;
  }
  if (c.type === 'MemberExpression' && !c.computed && c.property.name === 'map' && n.arguments.length === 1 &&
      n.arguments[0].type === 'Identifier') {
    const k = cx.get(n.arguments[0].name);
    if (!k || !k.fn || k.arity !== 1) bad(n, 'funzione di map');
    return `mapArrE (${expr(c.object, cx)}) (fun _m => ${k.call} _m)`;
  }
  if (c.type === 'MemberExpression' && !c.computed && c.property.name === 'push' && n.arguments.length === 1 &&
      c.object.type === 'Identifier' && cx.get(c.object.name) === 'acell')
    return `pushE ${leanStr(c.object.name)} (${expr(n.arguments[0], cx)})`;
  if (c.type === 'MemberExpression' && !c.computed && c.property.name === 'filter' && n.arguments.length === 1) {
    const f = n.arguments[0];
    if (f.type !== 'ArrowFunctionExpression' || f.params.length !== 1 || f.params[0].type !== 'Identifier' ||
        f.body.type === 'BlockStatement') bad(f, 'funzione di filter');
    const inner = cx.child(); inner.set(f.params[0].name, 'value');
    return `filterArrE (${expr(c.object, cx)}) (fun ${id(f.params[0].name)} => ${expr(f.body, inner)})`;
  }
  if (c.type === 'MemberExpression' && !c.computed && c.property.name === 'map' && n.arguments.length === 1) {
    const f = n.arguments[0];
    if (f.type !== 'ArrowFunctionExpression' || f.params.length !== 1 || f.params[0].type !== 'Identifier' ||
        f.body.type === 'BlockStatement') bad(f, 'funzione di map');
    const inner = cx.child(); inner.set(f.params[0].name, 'value');
    return `mapArrE (${expr(c.object, cx)}) (fun ${id(f.params[0].name)} => ${expr(f.body, inner)})`;
  }
  const fresh = c.type === 'Identifier' && cx.get(c.name) && cx.get(c.name).fresh;
  // Il budget passato a una funzione separata è lo stato condiviso `left`, non un argomento.
  const argNodes = fresh ? n.arguments.filter(a => !(a.type === 'Identifier' && cx.get(a.name) === 'budget')) : n.arguments;
  const args = argNodes.map(a => a.regex ? null : expr(a, cx));
  if (c.type === 'Identifier') {
    const k = cx.get(c.name);
    if (k && k.fn) {
      if (args.length !== k.arity) bad(n, 'arità');
      if (k.fresh) {
        const names = args.map((_, i) => `_c${n.start}_${i}`);
        return args.reduceRight((acc, a, i) => `(${a}) >>= fun ${names[i]} => ${acc}`,
          `callOut (${k.call} ${names.join(' ')})`);
      }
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
    if (c.object.type === 'Identifier' && c.object.name === 'Object' && m === 'hasOwn' && args.length === 2)
      return `hasOwnE (${args[0]}) (${args[1]})`;
    if (c.object.type === 'Literal' && c.object.regex) {
      if (m === 'test' && args.length === 1 && c.object.regex.flags === '')
        return `reTestE (${regex(c.object)}) (${args[0]})`;
      return bad(n, 'espressione regolare');
    }
    if (m === 'match' && n.arguments.length === 1 && n.arguments[0].regex) {
      if (n.arguments[0].regex.flags !== 'g') bad(n, 'flag');
      return `reMatchGE (${regex(n.arguments[0])}) (${expr(c.object, cx)})`;
    }
    const obj = expr(c.object, cx);
    if (m === 'has' && args.length === 1) return `mapHasE (${obj}) (${args[0]})`;
    if (m === 'get' && args.length === 1) return `mapGetVE (${obj}) (${args[0]})`;
    if (m === 'set' && args.length === 2 && c.object.type === 'NewExpression')
      return `mapSetVE (${obj}) (${args[0]}) (${args[1]})`;
    if (m === 'slice' && args.length === 1) return `sliceE (${obj}) (${args[0]})`;
    if (m === 'padEnd' && args.length === 2) return `padEndE (${obj}) (${args[0]}) (${args[1]})`;
    if (m === 'slice' && args.length === 2) return `slice2E (${obj}) (${args[0]}) (${args[1]})`;
    if (m === 'join' && args.length === 1) return `joinE (${obj}) (${args[0]})`;
  }
  return bad(n, 'chiamata');
}

// Espressioni regolari: classi, sequenze, alternative, ripetizioni avide, ancore.
const SPACE = [[9, 13], [32, 32], [160, 160], [5760, 5760], [8192, 8202], [8232, 8233], [8239, 8239],
  [8287, 8287], [12288, 12288], [65279, 65279]];
function regex(node) {
  const src = node.regex.pattern; let i = 0;
  const no = what => bad(node, 'espressione regolare: ' + what);
  const ranges = rs => `[${rs.map(([a, b]) => `(${a}, ${b})`).join(', ')}]`;
  function escape() {
    const c = src[i++];
    if (c === 's') return SPACE;
    if (c === 'd') return [[48, 57]];
    if (c === 'w') return [[48, 57], [65, 90], [95, 95], [97, 122]];
    if (c !== undefined && /[\\^$.*+?()[\]{}|\/-]/.test(c)) return [[c.charCodeAt(0), c.charCodeAt(0)]];
    return no('escape \\' + c);
  }
  function cls() {
    let neg = false, rs = [];
    if (src[i] === '^') { neg = true; i++; }
    while (src[i] !== ']') {
      if (i >= src.length) no('classe');
      let lo;
      if (src[i] === '\\') { i++; const e = escape(); if (e.length !== 1 || e[0][0] !== e[0][1]) { rs.push(...e); continue; } lo = e[0][0]; }
      else lo = src.charCodeAt(i++);
      if (src[i] === '-' && src[i + 1] !== ']') {
        i++; let hi;
        if (src[i] === '\\') { i++; const e = escape(); if (e.length !== 1 || e[0][0] !== e[0][1]) no('intervallo'); hi = e[0][0]; }
        else hi = src.charCodeAt(i++);
        if (hi < lo) no('intervallo');
        rs.push([lo, hi]);
      } else rs.push([lo, lo]);
    }
    i++;
    return `.cls ${neg} ${ranges(rs)}`;
  }
  function atom() {
    const c = src[i++];
    if (c === '^') return '.bol';
    if (c === '$') return '.eol';
    if (c === '[') return cls();
    if (c === '\\') return `.cls false ${ranges(escape())}`;
    if (c === '.' || c === '(' || c === ')' || c === '|' || c === undefined || /[*+?{}]/.test(c)) return no(c || 'fine');
    if (c.charCodeAt(0) > 0xFFFF) no('carattere');
    return `.cls false ${ranges([[c.charCodeAt(0), c.charCodeAt(0)]])}`;
  }
  function quant(a) {
    let lo, hi;
    const c = src[i];
    if (c === '*') { lo = 0; hi = 'none'; i++; }
    else if (c === '+') { lo = 1; hi = 'none'; i++; }
    else if (c === '?') { lo = 0; hi = 'some 1'; i++; }
    else if (c === '{') {
      const m = /^\{(\d+)(,(\d*))?\}/.exec(src.slice(i));
      if (!m) no('{');
      i += m[0].length; lo = +m[1];
      hi = m[2] === undefined ? `some ${lo}` : m[3] === '' ? 'none' : `some ${+m[3]}`;
      if (m[3] && +m[3] < lo) no('{m,n}');
    } else return a;
    if (src[i] === '?') no('quantificatore pigro');
    if (a === '.bol' || a === '.eol') no('ancora ripetuta');
    return `(.rep (${a}) ${lo} (${hi}))`;
  }
  function seq() {
    const parts = [];
    while (i < src.length && src[i] !== '|') parts.push(quant(atom()));
    return parts.length ? parts.map(p => `(${p})`).reduceRight((acc, p) => `(.seq ${p} ${acc})`) : '.empty';
  }
  function alt() {
    const a = seq();
    if (src[i] === '|') { i++; return `(.alt ${a} ${alt()})`; }
    return a;
  }
  return alt();
}

// Un blocco diventa una catena di Stmt; le dichiarazioni avvolgono il resto.
function block(stmts, cx) {
  if (stmts.length === 0) return 'skip';
  const [s, ...rest] = stmts;
  if (s.type === 'VariableDeclaration') {
    if (s.declarations.length !== 1)
      return block([...s.declarations.map(d => ({ ...s, declarations: [d] })), ...rest], cx);
    const d = s.declarations[0];
    if (d.init && d.init.type === 'NewExpression' && d.init.callee.name === 'Map' && d.init.arguments.length === 0) {
      if (cellsUsed) bad(s, 'Map dell\'ambiente insieme a celle');
      mapUsed = true;
      const inner = cx.child(); inner.set(d.id.name, 'map');
      return `seq (resetEnv *> skip) (${block(rest, inner)})`;
    }
    if (d.id.type === 'Identifier' && d.init && d.init.type === 'ArrayExpression' && !d.init.elements.length &&
        pushed(rest, d.id.name)) {
      // Array locale modificato solo con push: cella con ambito, ripristinata all'uscita.
      if (!arrayCellOk(rest, d.id.name)) bad(s, 'uso dell\'array modificato');
      if (mapUsed) bad(s, 'celle insieme alla Map dell\'ambiente');
      cellsUsed = true;
      const inner = cx.child(); inner.set(d.id.name, 'acell');
      return `scopedS ${leanStr(d.id.name)} (arrE []) (${block(rest, inner)})`;
    }
    if (d.id.type === 'Identifier' && d.init && d.init.type === 'ObjectExpression' && d.init.properties.length === 1 &&
        d.init.properties[0].key.name === 'left' && d.init.properties[0].value.type === 'Literal' &&
        Number.isInteger(d.init.properties[0].value.value) && !assigned(rest, d.id.name)) {
      // Oggetto budget nuovo: imposta il contatore condiviso `left`.
      const inner = cx.child(); inner.set(d.id.name, 'budget');
      return `seq (setLeft (${d.init.properties[0].value.value}) *> skip) (${block(rest, inner)})`;
    }
    if (s.kind === 'let' && d.id.type === 'Identifier' && assigned(rest, d.id.name)) {
      // Una variabile modificata solo con ++ diventa una cella di stato.
      if (!onlyIncremented(rest, d.id.name)) bad(s, 'let riassegnata');
      if (mapUsed) bad(s, 'celle insieme alla Map dell\'ambiente');
      cellsUsed = true;
      const inner = cx.child(); inner.set(d.id.name, 'cell');
      return `letS (${expr(d.init, cx)}) fun _cell => seq (cellInit ${leanStr(d.id.name)} _cell *> skip) (${block(rest, inner)})`;
    }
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

function pushed(stmts, name) {
  let found = false;
  const walk = n => {
    if (!n || typeof n !== 'object') return;
    if (n.type === 'CallExpression' && n.callee.type === 'MemberExpression' && !n.callee.computed &&
        n.callee.property.name === 'push' && n.callee.object.name === name) found = true;
    for (const k in n) if (k !== 'parent') { const v = n[k]; Array.isArray(v) ? v.forEach(walk) : walk(v); }
  };
  stmts.forEach(walk);
  return found;
}

// L'array con ambito non deve avere alias: compare solo come oggetto di un
// accesso (push, length, indice, slice) o come valore restituito.
function arrayCellOk(stmts, name) {
  let ok = true;
  const walk = (n, parent, key) => {
    if (!n || typeof n !== 'object') return;
    if (n.type === 'Identifier' && n.name === name) {
      const member = parent && parent.type === 'MemberExpression' && key === 'object';
      const returned = parent && parent.type === 'ReturnStatement';
      if (!member && !returned) ok = false;
    }
    if (n.type === 'VariableDeclarator' && n.id.name === name) ok = false;
    if (n.type === 'AssignmentExpression' && n.left.name === name) ok = false;
    for (const k in n) if (k !== 'parent') { const v = n[k]; Array.isArray(v) ? v.forEach(w => walk(w, n, k)) : walk(v, n, k); }
  };
  stmts.forEach(s => walk(s, null, null));
  return ok;
}

function onlyIncremented(stmts, name) {
  let ok = true;
  const walk = n => {
    if (!n || typeof n !== 'object') return;
    if (n.type === 'AssignmentExpression' && n.left.name === name && n.operator !== '=' && n.operator !== '+=') ok = false;
    if (n.type === 'UpdateExpression' && n.argument.name === name && n.operator !== '++') ok = false;
    for (const k in n) if (k !== 'parent') { const v = n[k]; Array.isArray(v) ? v.forEach(walk) : walk(v); }
  };
  stmts.forEach(walk);
  return ok;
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
      if (s.expression.type === 'AssignmentExpression' && s.expression.operator === '=' &&
          s.expression.left.type === 'Identifier' && cx.get(s.expression.left.name) === 'cell')
        return `exprS (assignE ${leanStr(s.expression.left.name)} (${expr(s.expression.right, cx)}))`;
      if (s.expression.type === 'AssignmentExpression' && s.expression.operator === '+=' &&
          s.expression.left.type === 'Identifier' && cx.get(s.expression.left.name) === 'cell')
        return `exprS (assignE ${leanStr(s.expression.left.name)} (addE (cellE ${leanStr(s.expression.left.name)}) (${expr(s.expression.right, cx)})))`;
      if (s.expression.type === 'AssignmentExpression' && s.expression.left.type === 'Identifier' &&
          (preset.ignore || []).includes(s.expression.left.name) && !cx.get(s.expression.left.name)) {
        // Effetto su una variabile esterna esclusa dal preset: omesso e dichiarato nell'intestazione.
        ignored.push(source.slice(s.start, s.end));
        return 'skip';
      }
      return `exprS (${expr(s.expression, cx)})`;
    case 'IfStatement':
      return `ifS (${expr(s.test, cx)}) (${stmt(s.consequent, cx)}) (${s.alternate ? stmt(s.alternate, cx) : 'skip'})`;
    case 'ForStatement': {
      // Solo la forma for(let i=e; test; i++) con corpo che non assegna i.
      const d = s.init;
      if (!d || d.type !== 'VariableDeclaration' || d.kind !== 'let' || d.declarations.length !== 1 ||
          d.declarations[0].id.type !== 'Identifier' || !s.update || s.update.type !== 'UpdateExpression' ||
          s.update.operator !== '++' || s.update.argument.name !== d.declarations[0].id.name ||
          assigned([s.body], d.declarations[0].id.name)) bad(s, 'for');
      const name = d.declarations[0].id.name;
      cellsUsed = true;
      const inner = cx.child(); inner.set(name, 'icell');
      return `letS (${expr(d.declarations[0].init, cx)}) fun _cell => seq (cellInit ${leanStr(name)} _cell *> skip) ` +
        `(whileS (${expr(s.test, inner)}) (seq (${stmt(s.body, inner)}) (exprS (incE ${leanStr(name)}))) fuel)`;
    }
    case 'WhileStatement':
      // Il carburante è quello della funzione che contiene il ciclo.
      return `whileS (${expr(s.test, cx)}) (${stmt(s.body, cx)}) fuel`;
    case 'ForOfStatement': {
      const d = s.left;
      if (d.type === 'VariableDeclaration' && d.kind === 'let' && d.declarations[0].id.type === 'Identifier') {
        // for (let x of xs) con break e try: corpo come LStmt, senza sollevamento.
        const name = d.declarations[0].id.name;
        if (assigned([s.body], name)) bad(s, 'for-of con variabile riassegnata');
        const inner = cx.child(); inner.set(name, 'value');
        return `letS (${expr(s.right, cx)}) fun _xs => forOfL _xs (fun ${id(name)} => ${lstmtOf(s.body, inner)})`;
      }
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

// Istruzioni dentro un ciclo for-of con break: Ctl invece di Option.
function lstmtOf(s, cx) {
  switch (s.type) {
    case 'BlockStatement': {
      if (s.body.some(t => t.type === 'VariableDeclaration' || t.type === 'FunctionDeclaration')) bad(s, 'dichiarazione nel ciclo');
      if (!s.body.length) return 'pure .next';
      return s.body.map(t => lstmtOf(t, cx)).reduceRight((acc, h) => `lseq (${h}) (${acc})`);
    }
    case 'BreakStatement': if (s.label) bad(s, 'break con etichetta'); return 'brkS';
    case 'IfStatement':
      return `lifS (${expr(s.test, cx)}) (${lstmtOf(s.consequent, cx)}) (${s.alternate ? lstmtOf(s.alternate, cx) : 'pure .next'})`;
    case 'TryStatement': {
      // Solo try { ... } catch (e) { if (e !== LIMIT) throw e; ... }.
      const h = s.handler, e = h && h.param && h.param.name, first = h && h.body.body[0];
      const thr = first && first.type === 'IfStatement' && !first.alternate &&
        (first.consequent.type === 'BlockStatement' && first.consequent.body.length === 1 ? first.consequent.body[0] : first.consequent);
      if (s.finalizer || !e || !first || first.type !== 'IfStatement' || first.test.type !== 'BinaryExpression' ||
          first.test.operator !== '!==' || first.test.left.name !== e || first.test.right.name !== 'LIMIT' ||
          !thr || thr.type !== 'ThrowStatement' || thr.argument.name !== e ||
          h.body.body.slice(1).some(t => refers(t, e))) bad(s, 'try');
      return `tryLimitS (${lstmtOf(s.block, cx)}) (${lstmtOf({ type: 'BlockStatement', body: h.body.body.slice(1) }, cx)})`;
    }
    default: return `lstmt (${stmt(s, cx)})`;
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
    if (((v && v.fn && !v.rec) || (v && v.konst) || v === 'map' || v === 'budget' || v === 'cell') && !inner.get(k)) inner.set(k, v);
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

function refers(n, name) {
  if (!n || typeof n !== 'object') return false;
  if (n.type === 'Identifier' && n.name === name) return true;
  for (const k in n) if (k !== 'parent') { const v = n[k]; if (Array.isArray(v) ? v.some(w => refers(w, name)) : refers(v, name)) return true; }
  return false;
}

const top = new Ctx(); top.top = true;
const presets = {
  decide: { names: 'quant,decide', module: 'DecideJs', main: 'decide' },
  validate: { names: 'operators,ret,quant,validate', module: 'ValidateJs', main: 'validate' },
  parse: { names: 'print,notation,parse', module: 'ParseJs', main: 'parse' },
  concrete: { names: 'quant,concrete', module: 'ConcreteJs', main: 'concrete' },
  // Il confronto delle firme dentro run: witness e pool restano parametri astratti.
  // La firma dentro run: pool e decide restano parametri; decide è una funzione separata con
  // ambiente proprio e budget condiviso. Il contatore statistico used è escluso.
  signature: { names: 'signature', within: 'run', module: 'SignatureJs', main: 'signature', ignore: ['used'],
    abstract: { pool: { value: true, param: '(j_pool : Val)' },
      decide: { fn: true, fresh: true, arity: 2, call: 'j_decide', param: '(j_decide : Val → Val → M Val)' } } },
  // Il testimone mostrato per un controesempio: numero di punti e aperti come liste di punti.
  witness: { names: 'witness', module: 'WitnessJs', main: 'witness' },
  compare: { names: 'check', within: 'run', module: 'CompareJs', main: 'check',
    abstract: { witness: { fn: true, arity: 1, call: 'j_witness', param: '(j_witness : Val → M Val)' },
      pool: { value: true, param: '(j_pool : Val)' } } },
};
const preset = presets[process.env.MDA_EXTRACT || 'decide'];
if (!preset) throw new Error('MDA_EXTRACT: ' + Object.keys(presets).join(', '));
const nodes = new Map();
const scopes = [ast.body];
for (const s of ast.body) if (s.type === 'FunctionDeclaration') scopes.push(s.body.body);
if (preset.within) {
  // Funzione annidata dentro un'altra funzione di primo livello (anche dentro un ciclo).
  const outer = scopes.flat().find(s => s.type === 'FunctionDeclaration' && s.id.name === preset.within);
  const found = [];
  const walk = n => {
    if (!n || typeof n !== 'object') return;
    if (n.type === 'FunctionDeclaration' && n !== outer && preset.names.split(',').includes(n.id.name)) found.push(n);
    for (const k in n) if (k !== 'parent') { const v = n[k]; Array.isArray(v) ? v.forEach(walk) : walk(v); }
  };
  walk(outer);
  for (const f of found) { if (nodes.has(f.id.name)) throw new Error('nome ambiguo: ' + f.id.name); nodes.set(f.id.name, f); }
  for (const [k, v] of Object.entries(preset.abstract || {})) top.set(k, v.value ? 'value' : v);
}
for (const s of preset.within ? [] : scopes.flat()) {
  if (s.type === 'FunctionDeclaration') nodes.set(s.id.name, s);
  if (s.type === 'VariableDeclaration' && s.declarations.length === 1 && s.declarations[0].id.type === 'Identifier')
    nodes.set(s.declarations[0].id.name, s.declarations[0]);
}
let mapUsed = false, cellsUsed = false;
const ignored = [];
let lambdaSink = null, lambdaClosed = false;
const lambdas = [];
for (const name of preset.names.split(',')) {
  const n = nodes.get(name);
  if (!n) throw new Error('funzione assente: ' + name);
  mapUsed = cellsUsed = false;
  if (n.type === 'VariableDeclarator' && n.init.type === 'ObjectExpression') {
    // Costante: un oggetto letterale mai modificato.
    defs.push(`def k_${name} : M Val :=\n  ${expr(n.init, top.child())}`);
    top.set(name, { konst: `k_${name}` });
  } else if (n.type === 'VariableDeclarator' && n.init.type === 'NewExpression') {
    // Costante: una Map costruita da un array letterale, con eventuali funzioni come valori.
    lambdaSink = name;
    defs.push(`def k_${name} : M Val :=\n  ${expr(n.init, top.child())}`);
    lambdaSink = null;
    top.set(name, { konst: `k_${name}` });
  } else if (n.type === 'VariableDeclarator' && n.init.type === 'ArrowFunctionExpression' && refers(n.init.body, name)) {
    // Funzione freccia ricorsiva: def con carburante.
    const f = n.init;
    if (f.body.type === 'BlockStatement' || f.params.some(p => p.type !== 'Identifier')) bad(f, 'funzione freccia');
    const cx = top.child(); f.params.forEach(p => cx.set(p.name, 'value'));
    cx.set(name, { fn: true, rec: true, arity: f.params.length, call: `${name} fuel` });
    defs.push(`def ${name} : Nat → ${f.params.map(() => 'Val → ').join('')}M Val\n` +
      `  | 0, ${f.params.map(() => '_').join(', ')} => throwE .fuel\n` +
      `  | fuel + 1, ${f.params.map(p => id(p.name)).join(', ')} =>\n    ${expr(f.body, cx)}`);
    top.set(name, { fn: true, arity: f.params.length, call: `${name} fuel` });
  } else if (n.type === 'VariableDeclarator') {
    const f = n.init;
    if (f.type !== 'ArrowFunctionExpression' || f.body.type === 'BlockStatement') bad(f, 'funzione freccia');
    const cx = top.child(); f.params.forEach(p => cx.set(p.name, 'value'));
    defs.push(`def ${name} ${f.params.map(p => `(${id(p.name)} : Val)`).join(' ')} : M Val :=\n  ${expr(f.body, cx)}`);
    top.set(name, { fn: true, arity: f.params.length, call: name });
  } else if (n.type === 'FunctionDeclaration' && refers(n.body, name)) {
    // Funzione ricorsiva di primo livello: def con carburante.
    if (n.params.some(p => p.type !== 'Identifier')) bad(n, 'parametri');
    top.set(name, { fn: true, arity: n.params.length, call: nested(n, top) });
  } else {
    const cx = top.child();
    const names = n.params.map(p => p.type === 'AssignmentPattern' ? p.left.name : p.name);
    names.forEach(p => cx.set(p, p === 'budget' ? 'budget' : 'value'));
    let text = block(n.body.body, cx);
    // Parametro con valore predefinito: si applica quando l'argomento è undefined.
    n.params.forEach((p, i) => {
      if (p.type !== 'AssignmentPattern') return;
      const v = id(names[i]);
      text = `letS (condE (isUndefE (pure ${v})) (${expr(p.right, top.child())}) (pure ${v})) fun ${v} => ${text}`;
    });
    const params = names.filter(p => p !== 'budget');
    const abs = Object.values(preset.abstract || {}).map(v => v.param + ' ').join('');
    defs.push(`def ${name} ${abs}(fuel : Nat) ${params.map(p => `(${id(p)} : Val)`).join(' ')} : M Val :=\n  body (${text})`);
    top.set(name, { fn: true, arity: n.params.length, call: `${name} fuel` });
  }
}

const sha = require('crypto').createHash('sha256').update(source).digest('hex');
process.stdout.write(`-- Generato da extract.js: non modificare a mano.
-- Sorgente: engine.js, sha256 ${sha}
${ignored.map(t => '-- Omesso (variabile esterna esclusa dal preset): ' + t + '\n').join('')}import JsLib
namespace MDA.${preset.module}
open MDA.Js

${defs.join('\n\n')}

#print axioms ${preset.main}

end MDA.${preset.module}
`);
