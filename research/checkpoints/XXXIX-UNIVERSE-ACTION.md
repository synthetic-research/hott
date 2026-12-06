# XXXIX-E — Proof-carrying dependent actions and universe identity

Same PR #8, independent-calculus track. Previous exact-head
run 47665617342 at bec0a493 passed 191/191 Narya outcomes,
0/180 Narya layout violations. Apply two exact Ruff formatting
hunks and remove the extra blank line after the import block in
globular_coherence.py. This checkpoint adds no Narya declaration.

## 1. Computational benchmark, not a new univalence axiom

XXXIX-D compiled coherence into ordinary J. It did not make
universe paths compute. The relevant benchmark is existing
computational univalence: cubical type theories provide
universe paths with transport and composition, and Sterling
and Angiuli prove normalization for Cartesian cubical type
theory. We should not claim an alternative foundation merely
because we can execute one transport operation.

For this calibration restrict to a groupoid U of finite set
codes, with bijections as arrows (distinct codes of the same
cardinality are not identified). The arrow groupoid Eq(A,B)
in this case is the discrete set of bijections. This is the
set-universe fragment of XXXIX-A, not a universe classifying
arbitrary higher objects or itself. Keep sizes separate.

The path/equivalence operation ua in this fragment simply
presents a bijection as an inner arrow. Transport in the
decoded element family is application of that bijection;
inversion and composition use the actual inverse and
composite. This is computational in the finite representation.
Our question is what MORE is required for an arbitrary motive
over a universe identity.

## 2. A small operational counterexample to element-only beta

Consider the proposed syntax of XXXIX-D extended by a code U
of sets, El, a Bool code with elements 0,1, and ua on explicit
bijections. For exposition, let tr(q,x) abbreviate the special
J with motive El(B), for q:Id_U(A,B). Give the additional rule

    tr(ua(e),x) -> e(x).

Together with ordinary J(refl,P,d) -> d this specifies the
two computation cases, not a complete theory. Take the
nonidentity swap e:Bool~Bool, p=ua(e), and x=0.
The following path-sensitive motive is well typed:

    P(B,q) = Id_(El B)(tr(q,0),tr(q,0)),
    d = refl(0) : P(Bool,refl).

The special rule computes both occurrences of tr(p,0) to 1,
so J(p,P,d) has result type Id_(El Bool)(1,1). But the outer
J is still stuck: the path is not refl, and its motive is
not El(B). Its type admits the canonical refl(1), but no rule
in this proposed rewrite fragment computes the stuck term
to it. Even adding ua(id)->refl does not resolve this swap
case. A constant Bool motive supplies an even simpler stuck
closed term under those two rules alone.

This is a diagnostic of an underspecified reduction relation,
NOT a nonderivability theorem for univalence, a proof that
no further reduction can be sound, or a claim that ua-beta
fails to imply propositional univalence in an appropriate
host type theory. In particular, the derived term may be
propositionally equal to refl(1). Our issue is executable
dependent elimination for nonreflexive closed universe paths.
The example is a formal hand calculation, not a new typed
AST implementation of the extension.

## 3. Exact dependent-action compiler (external set fragment)

Use the equivalence-arrow groupoid T of XXXIX-A with
objects t=(A,B,p:A~B) and arrows f=(u,v) satisfying
v p = q u for t->s=(C,D,q). Let r:T->U select A and
i:U->T insert the identity equivalence. Then r i=id,
and k_t=(id_A,p):i r(t)->t defines a natural isomorphism.
In particular f k_t = k_s i r(f), and k_i(A)=id.

Take a covariant set action P:T->Set as a dependent motive,
and a covariant set action Q:U->Set as the parameters of
the reflexive branch. Let d:Q->P i be a natural map.
This allows arbitrary set-valued motives and parameters
provided their actions and naturality are supplied.
Define the compiled elimination

    J_d(t,x) = P(k_t)(d_(r t)(x)).

This is a natural map Q r -> P. For an arrow f:t->s:
    P(f) P(k_t) d_(r t)
    = P(k_s) P(i r(f)) d_(r t)
    = P(k_s) d_(r s) Q(r(f)).
The first equality is functoriality and the square for k;
the second is naturality of the branch. Reflexive
computation is strict in the chosen representation:
J_d(i A,x)=P(id)d_A(x)=d_A(x).
Conversely any natural map h:Q r->P with h i=d MUST
satisfy this formula by naturality along k_t, since
Q(r k_t)=id. Thus restriction and extension are inverse
on these natural map sets. This is an exact dependent
elimination result, not merely an element-transport test.

For any motive P, the maps P(k_t) also give a natural
isomorphism (P i) r -> P; this describes the whole motive
up to coherent isomorphism without asserting that its
fibres are literally constant. It does not mean one can
discard p from type checking. The graph motive below
changes its actual admissible elements with p.

If the input actions vary over observation contexts, and
the action, branch and k are reindexed strictly by the
given substitution, the same formula commutes with
restriction, by composition. This is a conditional
equivariance statement; no actual marked comparison
action or cube-dependent motive checker is constructed.
The formula does not yet handle groupoid-valued or
higher motives, where coherence of P and its branch
must be expressed in the corresponding higher language.

## 4. Executable proof-carrying finite actions

universe_action.py implements the full finite groupoid T
on three codes (two distinct two-element sets and one
singleton). A square from t=(A,B,p) to s=(C,D,q) is
determined by u:A~C, with v=q u p^{-1}. The compiler
accepts arbitrary finite tables of fibre elements and
bijections for every square, checking:
  - the exact domain of objects and arrows;
  - all arrow typing and bijectivity;
  - all identity and composition equations;
  - the branch's typing and naturality for Q=El.
The actual evaluator is one lookup of P(k_t) on the
reflexive branch value. This is a finite decision
procedure for explicit tables, not a check of arbitrary
program equality or a dependent universe syntax.
Assertions must be enabled; this is not a hardened parser.

The particular test uses P(t)={(x,y) | y=p(x)} and
P(u,v)(x,y)=(u(x),v(y)). This is well typed exactly
because v p=q u. The branch d_A(x)=(x,x) is natural.
The swap loop changes the graph from ((0,0),(1,1))
to ((0,1),(1,0)); the path itself matters. An element
transport evaluator alone does not supply the checked
action on this dependent graph.

The test enumerates all identity squares, composable
squares and naturality equations, then every assignment
of maps Q(A)->P(t) with the reflexive branch fixed.
Of these 4096 assignments exactly one obeys the k_t
naturality equations, and that one was checked natural
on ALL squares. This directly calibrates the inverse
restriction/extension result in this finite case.

Two negative tests are distinct. Reversing the action
on a single nonidentity square preserves arrow
bijectivity and typing but violates composition.
The checker rejects it. A constant reflexive branch
at one two-element code has the right fibre type but
is not natural under its swap automorphism; the checker
rejects it as well. These tests address the additional
data needed beyond type-correct element transport.

Local execution (exact committed blob):
    9 triples, 129 squares, 9 identities, 2049 action compositions
    3 J beta, 257 dependent naturality, 4096 candidate maps, 1 extension
    nontrivial universe loop computes graph transport;
    two invalid certificates rejected

## 5. Research decision and remaining gap

The new calculation separates three things:
  (a) ua and its action on decoded elements;
  (b) dependent transport of arbitrary well-formed motives
      over equivalence data, including their coherence;
  (c) effective conversion of syntax containing those motives.

For finite explicit action tables, (b) is executable by
a certified action and the singleton contraction. This is
a special case of classical groupoid semantics, not a
claim of a novel model. For a general dependent type theory
we cannot require users to enumerate an action for every
type family; action and coherence must be generated by the
type-forming rules. In the higher setting of XXXIX-B/C,
an action has nontrivial higher identity data, so strict
set-valued functor laws cannot be the entire solution.
A synthetic higher action interface whose coherence
is generated from syntax would be the next meaningful
target. Start with dependent Sigma, Pi, Id and their
action equations, test closure with nontrivial path
dependent motives; then examine the universe itself.
The finite set fragment cannot classify its own
groupoid of codes, even with larger cardinal bounds.

The benchmark in existing cubical theories is full
dependent computation and normalization, not just
ua-beta. We retain our separate semicartesian observation
index and have NOT selected cubical syntax for inner
identity, but must compare any candidate with those
known results. Neither the native comparison realization
nor full computational univalence is established here.
No native axioms, proof holes or test expectations
changed. Exact-head CI/new Python lint pending.

## References

- Sterling and Angiuli, Normalization for Cubical Type
  Theory, https://arxiv.org/abs/2101.11479
- Cubical Agda documentation, computational univalence,
  https://agda.readthedocs.io/en/v2.6.2.2/language/cubical.html
- Angiuli et al., Computational Higher Type Theory III:
  Univalent Universes and Exact Equality,
  https://arxiv.org/abs/1712.01800
- The prior XXXIX-A/B/C notes for the strict groupoid and
  coherent higher path construction.
