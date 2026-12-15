// Compile-time companions of L019-virtual-docs (DESIGN.md "Compile stages"): the type stage does not know a
// document that is part rule, part sub-tree — an object rule with children under it (`p[k] := 1` beside
// `p.r.s := 3`) — so it refuses a variable ranging over that document with more ref behind it
// (`data.test.p[x][y]`), which OPA accepts; and it lets a composite or call segment into a package
// (`data.test[[x]]`), which OPA refuses as an undefined ref, a package's keys being strings. The first refusal
// is answered through the stage review, the second raised once every stage has passed.

import { writtenKey } from '../../compiler/modules.js';
import { mapRefs } from '../../core/ast.js';
import { afterStages, onStageError } from '../../core/compile.js';
import { CODES, regoError } from '../../core/errors.js';
import { KEYWORDS } from '../../core/syntax.js';
import { quote } from '../../core/text.js';
import { isNumber } from '../../core/value.js';

const IDENT = /^[A-Za-z_][A-Za-z0-9_]*$/;
const COMPOSITES = new Set(['ArrayTerm', 'ObjectTerm', 'SetTerm']);

// A term as OPA prints it inside an undefined-ref message.
function termText(term) {
  switch (term.kind) {
    case 'Scalar':
      if (typeof term.value === 'string') return quote(term.value);
      return isNumber(term.value) ? term.value.text : `${term.value}`;
    case 'Var': return term.name;
    case 'ArrayTerm': return `[${term.items.map(termText).join(', ')}]`;
    case 'SetTerm': return `{${term.items.map(termText).join(', ')}}`;
    case 'ObjectTerm':
      return `{${term.entries.map(([key, value]) => `${termText(key)}: ${termText(value)}`).join(', ')}}`;
    case 'Call': return `${termText(term.fn)}(${term.args.map(termText).join(', ')})`;
    case 'Ref': return refText(term);
    default: return term.text ?? '';
  }
}

// The ref as OPA prints it: a plain identifier segment dotted, every other segment bracketed.
function refText(ref) {
  let text = termText(ref.head);
  for (const seg of ref.path) {
    const dotted = seg.kind === 'Scalar' && typeof seg.value === 'string'
      && IDENT.test(seg.value) && !KEYWORDS.includes(seg.value);
    text += dotted ? `.${seg.value}` : `[${termText(seg)}]`;
  }
  return text;
}

const isDataRef = (ref) => ref.head.kind === 'Var' && ref.head.name === 'data';

// Every ref of the program, in its modules and its query.
function refsOf(program) {
  const refs = [];
  const collect = (ref) => {
    refs.push(ref);
    return ref;
  };
  for (const mod of program.modules) mapRefs(mod.rules, collect);
  mapRefs(program.query, collect);
  return refs.filter(isDataRef);
}

// The node the ground segments of `ref` name, with the index of the first segment past it: descending stops
// where a segment is not ground or names no child.
function descend(ref, tree) {
  let node = tree;
  let i = 0;
  while (i < ref.path.length && ref.path[i].kind === 'Scalar') {
    const child = node.children.get(writtenKey(ref.path[i].value));
    if (child === undefined) break;
    node = child;
    i += 1;
  }
  return { node, i };
}

// Whether `ref` ranges a variable (or a pattern) over a document that is part rule, part sub-tree, with more
// ref behind it: the shape the type stage refuses and OPA accepts, the variable selecting a child's document
// as readily as a rule's value.
function rangesOverMixed(ref, tree) {
  const { node, i } = descend(ref, tree);
  return i < ref.path.length - 1 && node.rules !== null
    && (node.rules.kind === 'object' || node.rules.kind === 'ref') && node.children.size > 0;
}

// Whether `ref` puts a composite or call segment into a package whose keys are all strings: OPA's undefined
// ref, as a non-string constant segment there is. OPA's checker judges only the first two segments of a data
// ref this way; deeper, the ref is a rule's document and selects nothing instead.
function compositeIntoPackage(ref, tree) {
  const { node, i } = descend(ref, tree);
  if (i > 1 || i >= ref.path.length || node.rules !== null || node.children.size === 0) return false;
  if (![...node.children.values()].every((child) => typeof child.key === 'string')) return false;
  const seg = ref.path[i];
  return COMPOSITES.has(seg.kind) || seg.kind === 'Call';
}

onStageError((stage, error, program) => {
  if (stage !== 'types' || program.tree === null || !Array.isArray(error?.errors)) return false;
  const valid = new Set(refsOf(program).filter((ref) => rangesOverMixed(ref, program.tree)).map(refText));
  return valid.size > 0 && error.errors.every((e) => e.code === CODES.type
    && e.message.startsWith('undefined ref: ') && valid.has(e.message.slice('undefined ref: '.length)));
});

afterStages((program) => {
  if (program.tree === null) return;
  for (const ref of refsOf(program)) {
    if (compositeIntoPackage(ref, program.tree)) {
      throw regoError(CODES.type, `undefined ref: ${refText(ref)}`);
    }
  }
});
