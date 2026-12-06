# XXXIX-D — A local globular coherence compiler and a conversion boundary

Same PR #8. XXXIX-C showed that paths of observation objects
have a uniform derived path signature in a homotopical model,
but that observation depth cannot create homotopy. Here we
test a uniform local syntax rather than add another assumed
higher semantic structure. This is a small fragment of ordinary
intensional identity type theory, not yet an independent
computational univalent theory.

## 1. Prior art and scope

Brunerie's thesis (appendix A, arXiv:1606.05916) uses
contractible contexts to describe weak infinity-groupoid
coherence operations. Finster and Mimram's CaTT
(arXiv:1706.02866) builds a type theory for weak omega-categories
from globular pasting contexts and coherence rules; the model
comparison is developed in Benjamin, Finster and Mimram
(arXiv:2106.04475). Their directed category structures should
not be equated with the symmetric identity theory we seek.
The literature on internal infinity-groupoids is also directly
relevant: Allioux, Finster and Sozeau, arXiv:2105.00024,
construct a notion internal to type theory equivalent to its
universe of types. That result already works in a host type
theory; it is not a standalone computational construction of
a univalent universe. The strictly unital CaTT development
(Finster, Reutter, Rice and Vicary, arXiv:2007.08307) is a
useful benchmark for carefully chosen definitional equations,
not a license to impose arbitrary coherence as conversion.

The narrower question here is whether a small identity syntax
can compile locally justified coherence into explicit proof
terms, with a decidable conversion relation and substitution
stability, before trying to add universes and observations.
No originality is claimed for path induction or the
contractible-context argument.

## 2. Based-path expansion, relative to an arbitrary context

For a well-formed context Gamma and term a:A in it, extend by

    Gamma, y:A, p:Id_A(a,y).

Here y and p are NEW variables, and A and a are typed in the
prefix. The projection has a reflexive section setting y=a,
p=refl(a). This is a relative contractible expansion in the
identity semantics; Gamma itself need not be contractible.
Iterate finitely, with the next anchor a_i allowed to depend
on previous pairs. Let Gamma+E be the resulting telescope
and c_E:Gamma -> Gamma+E its collapse substitution, obtained
by eliminating the pairs from last to first.

For any type T in Gamma+E and an actual checked term

    Gamma |- d : T[c_E],

there is a compiled term C(E,T,d) : T in Gamma+E. The input d
is essential; we do NOT assert inhabitation of every type
or every parallel boundary.

Proof by induction on the length of E. The empty telescope
returns d. For the last pair (y,p) anchored at a:A, set
T_0=T[y:=a,p:=refl(a)] in the prefix. Compile its branch
using the preceding telescope. In the full context, weaken
that branch, introduce fresh motive binders u:A and
v:Id_A(a,u), and form the ordinary based eliminator

    J(p, (u,v). T[y:=u,p:=v], C(E_0,T_0,d)).

Its type is T by the J typing rule and capture-avoiding
substitution. This proves the compiler's typing, including
when A is an iterated identity type. The compiler introduces
exactly one J for each pair (apart from proof terms already
in annotations, anchors and seed). It does not expand a
globular coherence into a fixed-dimensional primitive.

Substitution by the reflexive section for the last pair
reduces the outer J to the branch. Iterating this calculation
gives C(E,T,d)[c_E] = d judgmentally in this fragment.
For any typed substitution sigma:Delta->Gamma, extend
sigma to the new telescope using fresh pairs and reindexed
anchors. Collapse commutes with this extended substitution:
the two composites agree on base variables and on every
pair, inductively, since substitution commutes with refl.
Induction on the compiler then shows that compiling the
reindexed goal and seed agrees with reindexing the compiled
term, up to alpha-renaming of the motive binders. Arbitrary
typed substitutions into the full telescope are handled
by ordinary substitution of its compiled J term; they need
not themselves be expansions by fresh pairs.

This is a finite, dimension-uniform compiler for a restricted
relative coherence rule. It does not decide whether an
arbitrary context admits a contraction, or whether an
arbitrary goal has a proof.

## 3. Minimal conversion calculus

globular_coherence.py represents a single atomic type, variables,
iterated Id types, refl and the explicitly annotated based J.
The source and target of a J are inferred from its path.
The two motive binders are scoped ONLY over its motive,
not over the path or the reflexive branch. Checking is
syntax directed on already well-formed contexts; all
variable names are allocated by the fresh supply. This
is a research AST experiment, not an untrusted input parser.

The only non-alpha conversion is contextual J(refl(a),P,d)
-> d. In this based syntax d is already a term in the
outer context; no term substitution is needed in the beta
reduction itself. The motive is checked by type inference
under the two binders; its two instances are formed by
capture-avoiding substitution during typing, not reduction.

For the finite AST fragment, this rewrite terminates by
strict decrease of tree size. Confluence can be shown by
local confluence and termination: disjoint steps commute;
a redex inside an erased argument disappears in the root
step, a redex inside the retained branch can be taken
after the root step; nested redexes at a path with outer
refl leave it with outer refl. There are no distinct root
rules. Hence bottom-up normalization followed by comparison
modulo alpha is a decision procedure for this conversion.
This proof is about the stated rewrite relation on finite
ASTs; the checker is a direct recursive implementation
on well-scoped generated syntax, not a mechanically
verified implementation of all MLTT structural rules.
It has no Pi, Sigma, inductive types, universe codes or
univalence computation. Adding these would require a new
metatheory, not the same tree-size argument.

Crucially a neutral path does not normalize to reflexivity.
The compiler does not add a conversion identifying
all terms of Id or all coherence witnesses.

## 4. Executable evidence and a negative calibration

The script defines composition using based J on the second
path. For each inner dimension 1..5, it takes an arbitrary
base point (at the higher levels a variable of iterated
loop type), extends by three composable based paths and
compiles an associator between the two composites using
the reflexive seed refl(refl(anchor)). Their open composite
terms are not judgmentally equal. The generated higher
path checks in the fragment, and collapses to its supplied
seed. Reindexing substitutes reflexivity for arbitrary
higher base loops and freshens the whole telescope, rather
than only comparing closed reflexive terms.

Local execution produced:
    5 typed associators, 5 reflexive computations, 5 reindexings
    wrong branches and invalid loop expansion rejected;
    S3 noncommutation retained

Wrong-dimensional seeds fail at each tested level. An
attempt to treat an independently given loop at a fixed
endpoint as an expansion is rejected: the endpoint was
not newly bound. This is not just a syntax convention:
in the one-object groupoid B S3 the two transpositions
(12) and (23) compose in different orders to different
arrows, with no higher identity between them. Therefore
a universal coherence filling arbitrary parallel
composites, or contracting all fixed loops, is unsound
already at this level. The script checks the permutation
calculation, not an interpretation of all compiled J
terms into that groupoid. The uniform compiler theorem
is the structural induction above, not an inference
from five tested levels.

## 5. Implication for marked observations

Any observation-indexed family of these local typed
telescopes whose reindexing acts by typed substitutions
has the compiler naturality just proved. In particular
the canonical tuple substitutions can select/reindex
local programs without changing their coherence macro
expansion, up to alpha. This gives a conditional
syntax-level local coherence operation suitable for
the derived path signature of XXXIX-C. It is not yet a
language of arbitrary dependent motives on whole
observation trees, a proof of crossing compatibility
for the actual comparison tuples, or a native realizer.

There is another important computational boundary.
Even the special binary-tree signature with discrete
two-element local data cannot have decidable conversion
that identifies EXACTLY all semantically equal arbitrary
total computable observation programs. Consider a
computable sequence whose nth bit is 1 iff a fixed
machine has halted within n steps; each bit is total
by bounded simulation. Its extensional equality to
the zero sequence is equivalent to nonhalting. Encode
this sequence at the nodes of one fixed branch of
the tree and zero elsewhere. Hence a hypothetical
decidable extensional equality for that expressive
program language would decide the halting problem.
This is conditional on admitting such general total
programs (bounded simulation is enough), not an
obstruction for the finite automaton fragment of
XXXVIII-K/M, and not an impossibility theorem for
decidable judgmental conversion in HoTT. A syntactic
conversion can be incomplete for semantic equality.
The derived path signature is not an instruction
to compare all observations for conversion.

## 6. Next objective

The next genuinely decisive local step is not more
coherence generation: this compiler already assumes
the ordinary J rule, and ordinary MLTT already supports
unbounded iterated Id. Introduce a small typed universe
fragment and an explicit equivalence-to-path operation
with transport computation, preferably using the
equivalence witnesses rather than semantic equality
of arbitrary codes. Test it on a nontrivial automorphism
and on dependent motives that observe the path itself.
Keep higher path transport (e.g. transformations of
equivalences) and coherence explicit; a first-order
rewrite transport rule on elements does not establish J
for arbitrary motives over universe paths. A useful
negative calibration is a stuck universe J at a nontrivial
equivalence even when ordinary transport computes.
Compare against existing computational univalence
approaches; do not infer a full univalent kernel from
this restricted compiler. Native comparison fibrancy
remains separate.

## Verification

Previous exact-head run 47664859599 at 3dcaef14 passed
191/191 expected Narya outcomes and 0/180 layout violations.
The only lint failure was one Ruff layout hunk in
path_coalgebra.py; applied exactly. The new script was
run locally using Python and its exact SHA-256 git blob
checked before push. No native declarations or test
expectations changed. New Python lint and combined-head
CI remain pending.

References:
- https://arxiv.org/abs/1606.05916
- https://arxiv.org/abs/1706.02866
- https://arxiv.org/abs/2106.04475
- https://arxiv.org/abs/2105.00024
- https://arxiv.org/abs/2007.08307
