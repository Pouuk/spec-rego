# L019-virtual-docs

A package is a document: the extent of its rule-tree node, an object of every child's document (a rule's value, a
sub-package's extent), undefined rules and functions left out, merged over the base document at the same path.

The evaluation core already answers a ref that ends at a package and one whose segments are all ground. This leaf
takes over refs into `data` that range an unbound variable over the rule tree — `data.test[x]`, `data[x].p`,
`data.a[x][y]` — which the core answered only for a flat package with no base document under it. The walk descends
the rule tree and the base document together; at a variable it yields the base document's entries first, in their
order, a child at a base key merged into that entry, then the children the base does not hold in key order,
computing each child's document as its turn comes, so an early-stopping consumer never evaluates a sibling it did
not reach (a conflicting sibling still raises when reached). Rule values come from each kind's own evaluator, so an
object rule's children, a ref head's subtree, defaults and else chains all read as they do ground. The `extent`
hook answers the same document directly.

A pattern segment — `data.test.a[[x, 2]]`, `data.test.p[{"k": x}]` — ranges the same keys, matching each against
the pattern and computing only the documents that match: an object rule's matched keys alone, a ref rule set's
matched branch alone, so a conflicting or failing sibling is never evaluated. Two compile-time companions sit
beside the walk: a variable ranging over a document that is part rule, part sub-tree (`data.test.p[x][y]` over
`p[k] := 1` beside `p.r.s := 3`) is OPA's, though the type stage refuses it, and a composite or call segment into
a package (`data.test[[x]]`) is OPA's undefined-ref error, a package's keys being strings.

A ref whose segments are all ground or bound is walked the same way, so a package's extent merges the base
document at every level, not only at the path the ref stops at; an empty package over a non-object base
document leaves the base standing. The base conflicts the modules stage leaves are refused here too: a
function whose path the base document holds, and any rule under a base value that is no object, an array
included, are OPA's conflicting-rule error. An array pattern ranges array keys alone and an object pattern
object keys alone, matched before any child's document is computed.
