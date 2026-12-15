// The document under one key of a ref rule set for L019-virtual-docs, for a pattern segment that matched
// that key: only the rules that can contribute to it are evaluated, so a conflicting or failing sibling
// branch (`a[[3, 4]].b` beside the matched `a[[1, 2]].b`) is never touched, as OPA's ground-prefix
// evaluation leaves it. The rule document merges over the base document at the key, and a child's document
// over both.

import { writtenKey } from '../../compiler/modules.js';
import { Env } from '../../core/env.js';
import { CODES, regoError } from '../../core/errors.js';
import { evalBody, evaluate } from '../../core/eval.js';
import { headValues } from '../../core/rule-values.js';
import { equal, keyOf, objectOf, setOf } from '../../core/value.js';
import { baseStep } from '../eval/lookup.js';
import { childDocument, guarded, overlay } from './document.js';

const CONFLICT = 'object keys must be unique';
const conflict = () => regoError(CODES.evalConflict, CONFLICT);

// A rule head's dynamic tail: its segments from the first that is not ground.
function dynamicTail(ref) {
  const cut = ref.path.findIndex((seg) => seg.kind !== 'Scalar');
  return cut === -1 ? [] : ref.path.slice(cut);
}

// Whether a head's first segment can give `key`: a ground segment only when it is that key, a variable or a
// pattern segment always (its keys are known only by evaluating the rule).
function firstKeyFits(seg, key, ctx) {
  if (seg.kind === 'Var') return true;
  const vars = seg.kind === 'ArrayTerm' ? seg.items : seg.kind === 'ObjectTerm' ? seg.entries.flat() : [];
  if (vars.some((term) => term.kind === 'Var')) return true;
  const [first] = evaluate(seg, Env.of(ctx));
  return first !== undefined && equal(first[0], key);
}

// The rules of the subtree at `node` that can contribute under `key`, each with its head segments relative
// to the node: a descendant's ground path first, then the head's dynamic tail.
function gather(node, key, extra, out, ctx) {
  if (node.rules !== null && node.rules.kind !== 'function') {
    const fixed = extra.map((value) => ({ kind: 'Scalar', value, text: '' }));
    for (const rule of node.rules.rules) {
      const rel = [...fixed, ...dynamicTail(rule.ref)];
      if (rel.length > 0 && firstKeyFits(rel[0], key, ctx)) out.push({ rule, rel });
    }
  }
  for (const child of node.children.values()) {
    if (extra.length === 0 && !equal(child.key, key)) continue;
    gather(child, key, [...extra, child.key], out, ctx);
  }
}

function cellValue(cell) {
  if (cell.t === 'v') return cell.v;
  if (cell.t === 's') return setOf(cell.s);
  return objectOf([...cell.m.values()].map(([k, child]) => [k, cellValue(child)]));
}

// Puts `value` at `keys` under the cell `root`, a set leaf collecting its values, a differing value at one
// place the conflict error.
function put(root, keys, value, asSet) {
  let cell = root;
  for (const key of keys.slice(0, -1)) {
    if (cell.t !== 'o') throw conflict();
    const id = keyOf(key);
    if (!cell.m.has(id)) cell.m.set(id, [key, { t: 'o', m: new Map() }]);
    cell = cell.m.get(id)[1];
  }
  const key = keys[keys.length - 1];
  const id = keyOf(key);
  const slot = cell.m.get(id);
  if (asSet) {
    if (slot === undefined) cell.m.set(id, [key, { t: 's', s: [value] }]);
    else if (slot[1].t === 's') slot[1].s.push(value);
    else throw conflict();
  } else if (slot === undefined) {
    cell.m.set(id, [key, { t: 'v', v: value }]);
  } else if (!equal(cellValue(slot[1]), value)) {
    throw conflict();
  }
}

// The document the ref rules under `node` give at `key`, or undefined when none of them does.
function ruleDocument(node, key, ctx) {
  const entries = [];
  gather(node, key, [], entries, ctx);
  const root = { t: 'o', m: new Map() };
  for (const { rule, rel } of entries) {
    const asSet = rule.kind === 'set' || (rule.kind === 'ref' && rule.key !== null);
    const leaf = asSet ? rule.key : rule.value;
    const terms = leaf !== null ? [...rel, leaf] : rel;
    for (const env of guarded(evalBody(rule.body, Env.of(ctx)), ctx)) {
      for (const vals of guarded(headValues(terms, env), ctx)) {
        const keys = vals.slice(0, rel.length);
        if (!equal(keys[0], key)) continue;
        put(root, keys, leaf !== null ? vals[rel.length] : true, asSet);
      }
    }
  }
  const slot = root.m.get(keyOf(key));
  return slot === undefined ? undefined : cellValue(slot[1]);
}

/** The document at `key` of the ref rule set at `node`, over the base document `base` at the same place. */
export function refKeyDocument(node, base, key, ctx) {
  const baseChild = base === undefined ? undefined : baseStep(base, key);
  const child = node.children.get(writtenKey(key));
  const childDoc = child === undefined ? undefined : childDocument(child, baseChild, ctx);
  const ruleDoc = ruleDocument(node, key, ctx);
  if (ruleDoc === undefined) return childDoc ?? baseChild;
  const merged = baseChild === undefined ? ruleDoc : overlay(baseChild, ruleDoc);
  return childDoc === undefined ? merged : overlay(merged, childDoc);
}
