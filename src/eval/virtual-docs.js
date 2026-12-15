// L019-virtual-docs: Virtual documents: a ref that stops above rules (a package as an object), variables in refs over
// the rule tree, dynamic dispatch (DESIGN.md "Rules and documents").
//
// A package is a document: the extent of its node, an object holding every child's document — a rule's value, a
// sub-package's extent — with undefined rules and functions left out, merged over whatever base document sits at the
// same path. The evaluation core already answers a ref that ends at a package, and one whose segments are all
// ground; what it cannot do is range a variable over a node that holds sub-packages, or over a node with a base
// document under it. This leaf takes those refs over: the walk below descends the rule tree and the base document
// together, and at an unbound variable it yields each key of the merged document in OPA's order, computing a
// child's document only when its turn comes, so a consumer that stops early never pays for — or trips over — a
// sibling it never reached. A pattern segment (`data.test.a[[x, 2]]`) ranges the same keys, matching each
// against the pattern and computing only the documents that match. The extent hook is the same document, for
// whoever asks for a node's extent directly. The compile-time companions are in virtual-docs/checks.js.

import { writtenKey } from '../compiler/modules.js';
import { afterStages } from '../core/compile.js';
import { Env } from '../core/env.js';
import { CODES, regoError } from '../core/errors.js';
import { evalBody, evaluate, intercept, match } from '../core/eval.js';
import { landedRule } from '../core/landed.js';
import { defineHook } from '../core/registry.js';
import { entriesOf } from '../core/rule-values.js';
import { equal, keyOf } from '../core/value.js';
import { baseStep, valueStep, walkWithStep } from './eval/lookup.js';
import { objectRuleLookup } from './eval/rules.js';
import './virtual-docs/checks.js';
import { childDocument, extent, guarded, nodeValue, packageEntries } from './virtual-docs/document.js';
import { refKeyDocument } from './virtual-docs/ref-pattern.js';

const unbound = (seg, env) => seg.kind === 'Var' && !env.isBound(seg.name);

// The variables a term holds outside any nested ref or call.
function termVars(term, out = []) {
  if (term.kind === 'Var') out.push(term.name);
  else if (term.kind === 'ArrayTerm') term.items.forEach((item) => termVars(item, out));
  else if (term.kind === 'ObjectTerm') term.entries.forEach(([k, v]) => { termVars(k, out); termVars(v, out); });
  return out;
}

// A composite segment holding an unbound variable: a pattern the keys it ranges over are matched against. A
// set pattern binds nothing in OPA, so it is no pattern here.
const isPattern = (seg, env) => (seg.kind === 'ArrayTerm' || seg.kind === 'ObjectTerm')
  && termVars(seg).some((name) => !env.isBound(name));

// The [value, env] pairs of the ref segments path[idx..] walked into a document value: a variable ranges
// its keys, a pattern matches them, any other segment selects.
function* valueWalk(value, path, idx, env) {
  if (value === undefined) return;
  if (idx === path.length) {
    yield [value, env];
    return;
  }
  const seg = path[idx];
  if (unbound(seg, env)) {
    for (const [key, child] of entriesOf(value)) {
      yield* valueWalk(child, path, idx + 1, env.bind(seg.name, key));
    }
  } else if (isPattern(seg, env)) {
    for (const [key, child] of entriesOf(value)) {
      for (const bound of match(seg, key, env)) yield* valueWalk(child, path, idx + 1, bound);
    }
  } else {
    for (const [key, bound] of evaluate(seg, env)) {
      yield* valueWalk(valueStep(value, key), path, idx + 1, bound);
    }
  }
}

// The [value, env] pairs of a pattern segment over an object rule's document: only the keys the pattern
// matches are computed, a child's document and a rule's value at one key conflicting as OPA's do, the base
// document's matched entries first as a variable ranges them.
function* objectPattern(node, base, path, idx, env) {
  const seg = path[idx];
  const ctx = env.ctx;
  const matched = new Map();
  const record = (key, value, bound) => {
    const id = keyOf(key);
    if (matched.has(id) && !equal(matched.get(id).value, value)) {
      throw regoError(CODES.evalConflict, 'object keys must be unique');
    }
    if (!matched.has(id)) matched.set(id, { value, bound });
  };
  if (base !== undefined) {
    for (const [key, value] of entriesOf(base)) {
      for (const bound of match(seg, key, env)) record(key, value, bound);
    }
  }
  for (const rule of node.rules.rules) {
    for (const e1 of guarded(evalBody(rule.body, Env.of(ctx)), ctx)) {
      for (const [key, e2] of guarded(evaluate(rule.key, e1), ctx)) {
        const bounds = [...match(seg, key, env)];
        if (bounds.length === 0) continue;
        const values = rule.value === null ? [true]
          : [...guarded(evaluate(rule.value, e2), ctx)].map(([v]) => v);
        for (const value of values) for (const bound of bounds) record(key, value, bound);
      }
    }
  }
  for (const child of node.children.values()) {
    for (const bound of match(seg, child.key, env)) {
      const baseChild = base === undefined ? undefined : baseStep(base, child.key);
      const doc = childDocument(child, baseChild, ctx);
      if (doc !== undefined) record(child.key, doc, bound);
    }
  }
  for (const { value, bound } of matched.values()) {
    yield* valueWalk(value, path, idx + 1, bound);
  }
}

// A pattern segment over a node's document: its entries matched against the pattern, each matched document
// computed as it is reached.
// The keys a pattern ranges over at a ref rule set, read off its rules' heads without evaluating them: a
// ground first segment of a head's dynamic tail, the node's children, the base document's keys. Null when a
// head's first dynamic segment is not ground, so its keys are only known by evaluating the whole document.
function refKeys(node, base, env) {
  const keys = new Map();
  const add = (key) => keys.set(keyOf(key), key);
  if (base !== undefined) for (const [key] of entriesOf(base)) add(key);
  for (const child of node.children.values()) add(child.key);
  for (const rule of node.rules.rules) {
    const tail = rule.ref.path.slice(rule.ref.path.findIndex((seg) => seg.kind !== 'Scalar'));
    if (tail.length === 0) continue;
    if (termVars(tail[0]).length > 0) return null;
    const [first] = evaluate(tail[0], env);
    if (first === undefined) return null;
    add(first[0]);
  }
  return [...keys.values()];
}

// A pattern segment over a ref rule set: each candidate key the pattern matches is read on its own, so a
// conflicting or failing sibling branch is never evaluated.
function* refPattern(ref, node, base, path, idx, env) {
  const keys = refKeys(node, base, env);
  if (keys === null) {
    for (const [key, value] of entriesOf(nodeValue(node, base, env.ctx))) {
      for (const bound of match(path[idx], key, env)) {
        yield* valueWalk(value, path, idx + 1, bound);
      }
    }
    return;
  }
  for (const key of keys) {
    for (const bound of match(path[idx], key, env)) {
      const doc = refKeyDocument(node, base, key, bound.ctx);
      if (doc !== undefined) yield* valueWalk(doc, path, idx + 1, bound);
    }
  }
}

function* walkPattern(ref, node, base, path, idx, env) {
  const seg = path[idx];
  if (node.rules?.kind === 'object') {
    yield* objectPattern(node, base, path, idx, env);
    return;
  }
  if (node.rules?.kind === 'ref') {
    yield* refPattern(ref, node, base, path, idx, env);
    return;
  }
  const entries = node.rules === null
    ? packageEntries(node, base, env.ctx)
    : entriesOf(nodeValue(node, base, env.ctx));
  for (const [key, value] of entries) {
    for (const bound of match(seg, key, env)) {
      yield* valueWalk(value, path, idx + 1, bound);
    }
  }
}

// A ref that has reached a node holding rules: an object rule set answers a ground key itself and leaves the rest
// to its children; anything else is its value, and the rest of the ref walks into that value.
function* walkRules(ref, node, base, path, idx, env) {
  const rs = node.rules;
  if (isPattern(path[idx], env)) {
    yield* walkPattern(ref, node, base, path, idx, env);
    return;
  }
  if (rs.kind === 'object' && !unbound(path[idx], env)) {
    const lookup = landedRule('object', 'lookup') ?? objectRuleLookup;
    for (const [key, bound] of evaluate(path[idx], env)) {
      const hit = lookup(rs, key, bound.ctx);
      if (hit !== undefined) {
        yield* valueWalk(hit, path, idx + 1, bound);
      } else {
        const child = node.children.get(writtenKey(key));
        const baseChild = base === undefined ? undefined : baseStep(base, key);
        yield* walk(ref, path, idx + 1, child, baseChild, bound);
      }
    }
    return;
  }
  const value = nodeValue(node, base, env.ctx);
  if (value !== undefined) yield* valueWalk(value, path, idx, env);
}

// The [value, env] pairs of the ref segments path[idx..] from a rule-tree node (or no node) over the base
// document at the same place.
function* walk(ref, path, idx, node, base, env) {
  if (node === undefined) {
    if (idx < path.length && isPattern(path[idx], env)) {
      for (const [key, value] of entriesOf(base)) {
        for (const bound of match(path[idx], key, env)) {
          yield* valueWalk(value, path, idx + 1, bound);
        }
      }
      return;
    }
    yield* walkWithStep(base, path, idx, env, baseStep);
    return;
  }
  if (idx === path.length) {
    const value = nodeValue(node, base, env.ctx);
    if (value !== undefined) yield [value, env];
    return;
  }
  if (node.rules !== null) {
    yield* walkRules(ref, node, base, path, idx, env);
    return;
  }
  const seg = path[idx];
  if (isPattern(seg, env)) {
    yield* walkPattern(ref, node, base, path, idx, env);
    return;
  }
  if (unbound(seg, env)) {
    for (const [key, value] of packageEntries(node, base, env.ctx)) {
      yield* valueWalk(value, path, idx + 1, env.bind(seg.name, key));
    }
    return;
  }
  for (const [key, bound] of evaluate(seg, env)) {
    const child = node.children.get(writtenKey(key));
    const baseChild = base === undefined ? undefined : baseStep(base, key);
    if (child !== undefined || baseChild !== undefined) yield* walk(ref, path, idx + 1, child, baseChild, bound);
  }
}

// A ref into data that ranges a variable or a pattern over the rule tree is walked here; every other ref is
// the core's.
function evalVirtualRef(ref, env, next) {
  const ours = ref.head.kind === 'Var' && ref.head.name === 'data' && !env.isBound('data')
    && ref.path.some((seg) => unbound(seg, env) || isPattern(seg, env));
  return ours ? walk(ref, ref.path, 0, env.ctx.program.tree, env.ctx.data, env) : next();
}

defineHook('extent', (node, ctx) => extent(node, ctx));
intercept('node', 'Ref', evalVirtualRef);

// A pattern segment is also claimed in front of every other ref evaluator, once the first program has
// compiled: the ref-heads evaluator, registered after this leaf, answers a ref into a ref rule set itself and
// evaluates a pattern segment as a ground key, binding nothing. A `with` replacement still answers first.
let patternClaimed = false;
afterStages(() => {
  if (patternClaimed) return;
  patternClaimed = true;
  intercept('node', 'Ref', (ref, env, next) => {
    const ours = ref.head.kind === 'Var' && ref.head.name === 'data' && !env.isBound('data')
      && env.ctx.overrides?.withData === undefined
      && ref.path.some((seg) => isPattern(seg, env));
    return ours ? walk(ref, ref.path, 0, env.ctx.program.tree, env.ctx.data, env) : next();
  });
});
