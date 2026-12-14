'use strict';
// P0.3: decide() usa una sola Map e non ripristina i legami (studio/lean/Mutable.lean).
const test=require('node:test');
const assert=require('node:assert/strict');
const E=require('./engine.js')([[1,2]]);
const m=E.models[0];
const budget=()=>({left:1e6});

test('Nome riusato: il valore mutabile differisce, validate lo rifiuta',()=>{
 const shadowed=['all','y','X',['ex','x','X',['and',['all','x','X',['eq','x','x']],['eq','x','y']]]];
 assert.equal(E.decide(shadowed,m,budget()),false); // Mutable.shadowed_mutable
 assert.throws(()=>E.validate(shadowed));            // Mutable.shadowed_rejected
});

test('Nomi distinti o riusati in rami disgiunti: valore della semantica funzionale',()=>{
 const fresh=['all','y','X',['ex','x','X',['and',['all','z','X',['eq','z','z']],['eq','x','y']]]];
 E.validate(fresh);
 assert.equal(E.decide(fresh,m,budget()),true);
 const disjoint=['and',['ex','x','X',['eq','x','x']],['all','x','X',['eq','x','x']]];
 E.validate(disjoint);
 assert.equal(E.decide(disjoint,m,budget()),true);
});
