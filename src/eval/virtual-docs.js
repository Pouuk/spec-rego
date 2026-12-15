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
// sibling it never reached. The extent hook is the same document, for whoever asks for a node's extent directly.

import { writtenKey } from '../compiler/modules.js';
import { evaluate, intercept } from '../core/eval.js';
import { landedRule } from '../core/landed.js';
import { defineHook } from '../core/registry.js';
import { entriesOf } from '../core/rule-values.js';
import { compare, isObject, keyOf, objectOf } from '../core/value.js';
import { baseStep, valueStep, walkWithStep } from './eval/lookup.js';
import { objectRuleLookup } from './eval/rules.js';

const unbound = (seg, env) => seg.kind === 'Var' && !env.isBound(seg.name);

// The whole value of the rule set `rs`, from its own leaf's evaluator, cached on the context as the core caches it.
// A function is no document: its value here is undefined.
function ruleValue(rs, ctx) {
  if (rs.kind === 'function') return undefined;
  if (ctx.cache.has(rs)) return ctx.cache.get(rs);
  const value = landedRule(rs.kind, 'value');
  if (value === undefined) return undefined;
  const computed = value(rs, ctx);
  ctx.cache.set(rs, computed);
  return computed;
}

// The extent of a package node: an object of every child's document, undefined children left out.
function extent(node, ctx) {
  const pairs = [];
  for (const child of node.children.values()) {
    const value = childDocument(child, undefined, ctx);
    if (value !== undefined) pairs.push([child.key, value]);
  }
  return objectOf(pairs);
}

// The base value `base` with the virtual document `virtual` over it: objects merge key by key, and anywhere else
// the virtual document stands, unless it is an empty object, which leaves the base as it was.
function overlay(base, virtual) {
  if (isObject(base) && isObject(virtual)) {
    if (virtual.size === 0) return base;
    const pairs = [...base.entries()];
    for (const [key, value] of virtual.entries()) pairs.push([key, overlay(base.get(key), value)]);
    return objectOf(pairs);
  }
  return virtual;
}

// The document one child of a package contributes, over the base value at its key: a sub-package merges with the
// base document under it; a rule's value stands alone, and where the rule is undefined (or a function, which is no
// document) the base value, if any, is what the key holds.
function childDocument(child, baseChild, ctx) {
  if (child.rules === null) {
    const own = extent(child, ctx);
    return baseChild === undefined ? own : overlay(baseChild, own);
  }
  const value = ruleValue(child.rules, ctx);
  return value === undefined ? baseChild : value;
}

// Every [key, document] pair a variable ranges over at a package node: the base document's entries and the node's
// children under one set of keys, in OPA's order, each child's document computed as it is yielded.
function* packageEntries(node, base, ctx) {
  const slots = new Map();
  if (base !== undefined) {
    for (const [key, value] of entriesOf(base)) slots.set(keyOf(key), { key, child: undefined, base: value });
  }
  for (const child of node.children.values()) {
    const id = keyOf(child.key);
    slots.set(id, { key: child.key, child, base: slots.get(id)?.base });
  }
  const ordered = [...slots.values()].sort((a, b) => compare(a.key, b.key));
  for (const { key, child, base: baseChild } of ordered) {
    const value = child === undefined ? baseChild : childDocument(child, baseChild, ctx);
    if (value !== undefined) yield [key, value];
  }
}

// The document a node itself answers with, where a ref ends: its extent or rule value, over the base document.
function nodeValue(node, base, ctx) {
  if (node.rules === null) {
    const own = extent(node, ctx);
    return base === undefined ? own : overlay(base, own);
  }
  return childDocument(node, base, ctx);
}

// A ref that has reached a node holding rules: an object rule set answers a ground key itself and leaves the rest
// to its children; anything else is its value, and the rest of the ref walks into that value.
function* walkRules(node, base, path, idx, env) {
  const rs = node.rules;
  if (rs.kind === 'object' && !unbound(path[idx], env)) {
    const lookup = landedRule('object', 'lookup') ?? objectRuleLookup;
    for (const [key, bound] of evaluate(path[idx], env)) {
      const hit = lookup(rs, key, bound.ctx);
      if (hit !== undefined) {
        yield* walkWithStep(hit, path, idx + 1, bound, valueStep);
      } else {
        const child = node.children.get(writtenKey(key));
        const baseChild = base === undefined ? undefined : baseStep(base, key);
        yield* walk(path, idx + 1, child, baseChild, bound);
      }
    }
    return;
  }
  const value = nodeValue(node, base, env.ctx);
  if (value !== undefined) yield* walkWithStep(value, path, idx, env, valueStep);
}

// The [value, env] pairs of the ref segments path[idx..] from a rule-tree node (or no node) over the base
// document at the same place.
function* walk(path, idx, node, base, env) {
  if (node === undefined) {
    yield* walkWithStep(base, path, idx, env, baseStep);
    return;
  }
  if (idx === path.length) {
    const value = nodeValue(node, base, env.ctx);
    if (value !== undefined) yield [value, env];
    return;
  }
  if (node.rules !== null) {
    yield* walkRules(node, base, path, idx, env);
    return;
  }
  const seg = path[idx];
  if (unbound(seg, env)) {
    for (const [key, value] of packageEntries(node, base, env.ctx)) {
      yield* walkWithStep(value, path, idx + 1, env.bind(seg.name, key), valueStep);
    }
    return;
  }
  for (const [key, bound] of evaluate(seg, env)) {
    const child = node.children.get(writtenKey(key));
    const baseChild = base === undefined ? undefined : baseStep(base, key);
    if (child !== undefined || baseChild !== undefined) yield* walk(path, idx + 1, child, baseChild, bound);
  }
}

// A ref into data that ranges a variable over the rule tree is walked here; every other ref is the core's.
function evalVirtualRef(ref, env, next) {
  const ours = ref.head.kind === 'Var' && ref.head.name === 'data' && !env.isBound('data')
    && ref.path.some((seg) => unbound(seg, env));
  return ours ? walk(ref.path, 0, env.ctx.program.tree, env.ctx.data, env) : next();
}

defineHook('extent', (node, ctx) => extent(node, ctx));
intercept('node', 'Ref', evalVirtualRef);
