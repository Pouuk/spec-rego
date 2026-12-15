// The document of a rule-tree node for L019-virtual-docs (DESIGN.md "Rules and documents"): a package's
// extent, a child's document merged over the base document at its key, and the entries a variable ranges
// over at a package node, in OPA's order, each child's document computed as it is yielded.

import { CODES, RegoError } from '../../core/errors.js';
import { landedRule } from '../../core/landed.js';
import { entriesOf } from '../../core/rule-values.js';
import { compare, isObject, keyOf, objectOf } from '../../core/value.js';

// The whole value of the rule set `rs`, from its own leaf's evaluator, cached on the context as the core caches it.
// A function is no document: its value here is undefined.
export function ruleValue(rs, ctx) {
  if (rs.kind === 'function') return undefined;
  if (ctx.cache.has(rs)) return ctx.cache.get(rs);
  const value = landedRule(rs.kind, 'value');
  if (value === undefined) return undefined;
  const computed = value(rs, ctx);
  ctx.cache.set(rs, computed);
  return computed;
}

// The extent of a package node: an object of every child's document, undefined children left out.
export function extent(node, ctx) {
  const pairs = [];
  for (const child of node.children.values()) {
    const value = childDocument(child, undefined, ctx);
    if (value !== undefined) pairs.push([child.key, value]);
  }
  return objectOf(pairs);
}

// Whether a virtual document holds nothing but empty objects: an empty package's extent, which over a
// non-object base document leaves the base standing (the package defines no rule the base could conflict with).
function emptyExtent(virtual) {
  return isObject(virtual) && virtual.entries().every(([, value]) => emptyExtent(value));
}

// The base value `base` with the virtual document `virtual` over it: objects merge key by key, and anywhere else
// the virtual document stands, unless it is an empty object, which leaves the base as it was.
export function overlay(base, virtual) {
  if (isObject(base) && isObject(virtual)) {
    if (virtual.size === 0) return base;
    const pairs = [...base.entries()];
    for (const [key, value] of virtual.entries()) pairs.push([key, overlay(base.get(key), value)]);
    return objectOf(pairs);
  }
  if (base !== undefined && !isObject(base) && emptyExtent(virtual)) return base;
  return virtual;
}

// The document one child of a package contributes, over the base value at its key: a sub-package merges with the
// base document under it; a rule's value stands alone, and where the rule is undefined (or a function, which is no
// document) the base value, if any, is what the key holds.
export function childDocument(child, baseChild, ctx) {
  if (child.rules === null) {
    const own = extent(child, ctx);
    return baseChild === undefined ? own : overlay(baseChild, own);
  }
  const value = ruleValue(child.rules, ctx);
  return value === undefined ? baseChild : value;
}

// Every [key, document] pair a variable ranges over at a package node, in OPA's order: the base document's
// entries first, in their order, a child at a base key merged into that entry, then the children the base does
// not hold, in key order. Each child's document is computed as it is yielded.
export function* packageEntries(node, base, ctx) {
  const children = new Map([...node.children.values()].map((child) => [keyOf(child.key), child]));
  if (base !== undefined) {
    for (const [key, value] of entriesOf(base)) {
      const child = children.get(keyOf(key));
      if (child === undefined) yield [key, value];
      else {
        children.delete(keyOf(key));
        const doc = childDocument(child, value, ctx);
        if (doc !== undefined) yield [child.key, doc];
      }
    }
  }
  const rest = [...children.values()].sort((a, b) => compare(a.key, b.key));
  for (const child of rest) {
    const doc = childDocument(child, undefined, ctx);
    if (doc !== undefined) yield [child.key, doc];
  }
}

// The document a node itself answers with, where a ref ends: its extent or rule value, over the base document.
export function nodeValue(node, base, ctx) {
  if (node.rules === null) {
    const own = extent(node, ctx);
    return base === undefined ? own : overlay(base, own);
  }
  return childDocument(node, base, ctx);
}

// A builtin error inside a rule is set aside unless strict, as the rule's own leaf sets it aside.
export function* guarded(pairs, ctx) {
  try {
    yield* pairs;
  } catch (err) {
    const builtin = err instanceof RegoError && (err.code === CODES.evalType || err.code === CODES.evalBuiltin);
    if (!builtin || ctx.strict) throw err;
    ctx.builtinErrors.push(err);
  }
}
