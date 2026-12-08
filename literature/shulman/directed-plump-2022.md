# The directed plump ordering

Daniel Gratzer, Michael Shulman, Jonathan Sterling, [arXiv:2202.07329v2](https://arxiv.org/pdf/2202.07329v2), March 2022, four pages. Reading 9 December 2026: (0*1–2), §§1–3, including list accessibility proof and final summary. Screenshot failed; extracted PDF inspected. The [Agda formalisation](https://github.com/jonsterling/agda-directed-plump-ordering) is identified by the paper; its code was not inspected or executed. Paper states formalisation uses UIP and excludes the list well-foundedness lemma; the last W-tree accessibility proofs refer to that Agda work. No claim of a complete independently checked reconstruction.

## Construction

For a container A,B:A→U, take W=W_(A,B) with nodes ub(a,f), f:B(a)→W. Assume a binary shape operation a+b with B(a+b)=B(a)+B(b). Join u⊔v merges their root shapes and concatenates the families of subtrees. This is not a new parent above both u,v; it is a union of their immediate branching. For nonempty finite families, use iterated binary join.

The mutually generated relations are:
- u ≺ v if some nonempty finite family of immediate subtrees of v has join dominating u under ≤.
- u ≤ v if each immediate subtree of u is ≺ v.

Results (1*5–8): reflexivity of ≤, both transitivity laws, mixed transitivity (left/right flex), strict implies weak, join universal property under ≤, strict upper bounds closed under nonempty finite joins. In particular join is least up to the preorder, not necessarily unique as an actual W-tree. The tree with empty arity is least when it exists. ub(a,f) is a strict upper bound for each f(b). The paper's final theorem (3*4) includes the empty-arity premise explicitly.

## Well-foundedness

Accessibility Acc_R(x) is inductive: accessible if every R-predecessor is accessible. For an arbitrary well-founded relation on X, define a list relation: l' precedes l if l is nonempty and each entry of l' has a strict upper entry in l. The indexing function need not be injective; a predecessor list may be longer. The proof of (2*5–7) uses invariance under permutation and induction on accessibility of elements to show that adding a head y to an accessible tail preserves accessibility: partition a predecessor list according to domination by y or by the old tail, then build it from the accessible part by repeatedly adding smaller elements. The empty-list case must be accounted for separately when the tail is empty; the brief printed argument does not spell out this case. This is a proof sketch, not an independently mechanized lemma.

For W use the immediate-subtree relation (well-founded by W-induction) to define this list ordering. (3*2) proves accessibility of u whenever u≤join(l) for nonempty l, by induction on list accessibility. (3*3) specializes to singleton [u] and reflexivity. Details of those steps are delegated to Agda by the paper; not independently reconstructed here.

Finally close any starting container under finite sums of arities: C=List(A), D([])=0, D(a::c)=B(a)+D(c). Concatenation gives shape sums, the empty list gives a nullary shape, and W_(C,D) has all required bound operations.

## Scope

This is an ordering construction internal to MLTT, motivated by transfinite constructions. It is a possible source of level-indexing structure; it does not itself define a cumulative universe hierarchy, universe formation, level inference, a decision procedure for comparison, or HOTT normalization. Distinguish strict well-founded order, weak preorder, and equality of level expressions. Ordinary natural levels already have finite joins; the W-construction adds upper bounds for specified possibly infinite arities. No need for such large arities in our native HOTT objective has been demonstrated. Next: inspect Agda source, then separate papers about level algebra and universe-polymorphic type theory; no proof-source changes.
