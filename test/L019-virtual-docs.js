// L019-virtual-docs: a package as an object, variables in refs over the rule tree, dynamic dispatch. Expected
// outcomes are OPA v1.23.0's; a row is written as [its expressions' values, its bindings], an error as its code
// and message (a parse error as its code alone).

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const rowsOf = (arg) => JSON.parse(rego(arg)).map((row) => [row.expressions.map((e) => e.value), row.bindings ?? {}]);
const failure = (err) => (err.code === 'rego_parse_error' ? err.code : `${err.code}: ${err.message}`);
const run = (arg) => {
  try {
    return JSON.stringify(rowsOf(arg));
  } catch (err) {
    return failure(err);
  }
};

test('a variable ranges over sub-packages', () => {
  assert.equal(run({
    modules: ['package test.a\np := 1', 'package test.b\nq := 2'],
    query: 'data.test[x] = v',
  }), '[[[true],{"v":{"p":1},"x":"a"}],[[true],{"v":{"q":2},"x":"b"}]]');
});

test('a variable at the root ranges over packages', () => {
  assert.equal(run({
    modules: ['package test\np := 1', 'package other\nq := 2'],
    query: 'data[x] = v',
  }), '[[[true],{"v":{"p":1},"x":"test"}],[[true],{"v":{"q":2},"x":"other"}]]');
});

test('a variable then a ground segment dispatches into each package', () => {
  assert.equal(run({
    modules: ['package test.a\np := 1', 'package test.b\np := 2', 'package test.c\nq := 3'],
    query: 'data.test[x].p = v',
  }), '[[[true],{"v":1,"x":"a"}],[[true],{"v":2,"x":"b"}]]');
});

test('variables at several levels', () => {
  assert.equal(run({
    modules: ['package a.b\np := 1\nq := 2', 'package a.c\np := 3'],
    query: 'data.a[x][y] = v',
  }), '[[[true],{"v":1,"x":"b","y":"p"}],[[true],{"v":2,"x":"b","y":"q"}],[[true],{"v":3,"x":"c","y":"p"}]]');
});

test('iteration is in key order, rules and sub-packages together', () => {
  assert.equal(run({
    modules: ['package test\nz := 1', 'package test.a\np := 2', 'package test\nm := 3'],
    query: 'x := [k | data.test[k] = _]',
  }), '[[[true],{"x":["a","m","z"]}]]');
});

test('an undefined rule and a function are left out of the iteration', () => {
  assert.equal(run({
    modules: ['package test.a\np := 1 if { false }', 'package test.b\nf(x) := x', 'package test\nq := 2'],
    query: 'data.test[x] = v',
  }), '[[[true],{"v":2,"x":"q"}],[[true],{"v":{},"x":"a"}],[[true],{"v":{},"x":"b"}]]');
});

test('a base document under the package joins the iteration', () => {
  assert.equal(run({
    modules: ['package test.a\np := 1'],
    query: 'data.test[x] = v',
    data: '{"test":{"b":{"q":2}}}',
  }), '[[[true],{"v":{"p":1},"x":"a"}],[[true],{"v":{"q":2},"x":"b"}]]');
});

test('a sub-package merges over the base document at its key', () => {
  assert.equal(run({
    modules: ['package test.a\np := 1'],
    query: 'data.test[x] = v',
    data: '{"test":{"a":{"z":9}}}',
  }), '[[[true],{"v":{"p":1,"z":9},"x":"a"}]]');
});

test('an object rule and its children range together', () => {
  assert.equal(run({
    modules: ['package test\np[k] := 1 if { k := "a" }\np.q := 2'],
    query: 'data.test.p[x] = v',
  }), '[[[true],{"v":1,"x":"a"}],[[true],{"v":2,"x":"q"}]]');
});

test('a conflict in a sibling package is the conflict error', () => {
  assert.equal(run({
    modules: ['package test.a\np := 1', 'package test.b\np := 1\np := 2'],
    query: 'data.test[x].p = 1',
  }), 'eval_conflict_error: rule data.test.b.p produced conflicting values:\n  1 at module-1.rego:2\n  2 at module-1.rego:3');
});

test('a variable over an empty package tree is undefined', () => {
  assert.equal(run({
    modules: ['package test\np := 1'],
    query: 'data.nope[x] = v',
  }), '[]');
});

test('number keys of ref heads range as numbers', () => {
  assert.equal(run({
    modules: ['package test\na[1].b := "x"\na[2].b := "y"'],
    query: 'data.test.a[x] = v',
  }), '[[[true],{"v":{"b":"x"},"x":1}],[[true],{"v":{"b":"y"},"x":2}]]');
});

test('base entries range first, then the children the base does not hold', () => {
  assert.equal(run({
    modules: ['package test\nm := 1\nb := 2'],
    query: 'x := [k | data.test[k] = _]',
    data: '{"test":{"a":1,"z":2}}',
  }), '[[[true],{"x":["a","z","b","m"]}]]');
});

test('a variable over an object rule with children ranges both, with more ref behind it', () => {
  assert.equal(run({
    modules: ['package test\np[k] := 1 if { k := "a" }\np.q := 2\np.r.s := 3'],
    query: 'data.test.p[x][y] = v',
  }), '[[[true],{"v":3,"x":"r","y":"s"}]]');
});

test('a pattern segment matches ref-head keys, leaving a conflicting sibling alone', () => {
  assert.equal(run({
    modules: ['package test\na[[1, 2]].b := "x"\na[[3, 4]].b := 1\na[[3, 4]].b := 2'],
    query: 'data.test.a[[x, 2]] = v',
  }), '[[[true],{"v":{"b":"x"},"x":1}]]');
});

test('a pattern segment over an object rule computes only the matched key', () => {
  assert.equal(run({
    modules: ['package test\np[[1, 2]] := "x"\np[[3, 4]] := 1\np[[3, 4]] := 2'],
    query: 'data.test.p[[x, 2]] = v',
  }), '[[[true],{"v":"x","x":1}]]');
});

test('a composite segment into a package is the undefined-ref error', () => {
  assert.equal(run({
    modules: ['package test.a\np := 1'],
    query: 'data.test[[x]] = v',
  }), 'rego_type_error: undefined ref: data.test[[x]]');
});

test('a ground extent merges the base document at every level', () => {
  assert.equal(run({
    modules: ['package test.a\np := 1'],
    query: 'data.test = x',
    data: '{"test":{"a":{"q":9},"b":2}}',
  }), '[[[true],{"x":{"a":{"p":1,"q":9},"b":2}}]]');
});

test('an empty package over a non-object base document leaves the base standing', () => {
  assert.equal(run({
    modules: ['package test.a\n'],
    query: 'data.test = x',
    data: '{"test":5}',
  }), '[[[true],{"x":5}]]');
});

test('a function whose path the base document holds is the conflicting-rule error', () => {
  assert.equal(run({
    modules: ['package test\nf(x) := x\nq := 2'],
    query: 'data.test = x',
    data: '{"test":{"f":9}}',
  }), 'rego_compile_error: conflicting rule for data path test/f found');
});

test('a rule under an array base document is the conflicting-rule error', () => {
  assert.equal(run({
    modules: ['package test\np := 1'],
    query: 'data.test = x',
    data: '{"test":[1,2]}',
  }), 'rego_compile_error: conflicting rule for data path test/p found');
});

test('an array pattern over string keys matches nothing and evaluates no child', () => {
  assert.equal(run({
    modules: ['package test\np.a := 1\np.a := 2'],
    query: 'data.test.p[[x]] = v',
  }), '[]');
});
