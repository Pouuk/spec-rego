// The base document conflicts the modules stage leaves, for L019-virtual-docs: a function whose path the base
// document already holds, and any rule under a base value that is no object (an array included). OPA refuses
// both at compile time, naming the rule's path. Checked once per context, when a ref into data is first
// walked by the leaf, reading the rule paths off the tree itself.

import { CODES, regoError } from '../../core/errors.js';
import { isNumber, isObject, isString } from '../../core/value.js';

const checked = new WeakSet();

function* rulePaths(node) {
  if (node.rules !== null) yield node;
  for (const child of node.children.values()) yield* rulePaths(child);
}

function baseAt(base, path) {
  let cur = base;
  for (const seg of path) {
    if (cur === undefined) return { value: undefined, blocked: false };
    if (!isObject(cur)) return { value: undefined, blocked: true };
    cur = isString(seg) ? cur.get(seg) : isNumber(seg) ? cur.get(seg.text) : undefined;
  }
  return { value: cur, blocked: false };
}

export function checkBaseConflicts(ctx) {
  if (checked.has(ctx)) return;
  checked.add(ctx);
  for (const node of rulePaths(ctx.program.tree)) {
    const { value, blocked } = baseAt(ctx.data, node.path);
    if (blocked || (value !== undefined && node.rules.kind === 'function')) {
      const text = node.path.map((seg) => (isNumber(seg) ? seg.text : String(seg))).join('/');
      throw regoError(CODES.compile, `conflicting rule for data path ${text} found`);
    }
  }
}
