# XXXIX-F — Structural synthesis of dependent set actions

Same PR #8, independent-calculus track. This increment replaces
the supplied finite action tables of XXXIX-E with a restricted
type grammar whose actions are generated compositionally. It
does not introduce a native Narya rule or a full higher kernel.

## 1. Structural action rules

Let Gamma be an ordinary groupoid and A:Gamma->Set a
covariant action. The context extension Gamma.A has objects
(gamma,x) and an arrow over f:gamma->delta from x to x'
precisely when x'=A(f)x. Let B:Gamma.A->Set be a second action.
For a base arrow f, write a_f=A(f), and b_(f,x) for the
action of B on the unique lifted arrow from (gamma,x)
to (delta,a_f x).

A dependent sum action is

    (x,y) |-> (a_f x, b_(f,x) y).

This is typed at the actual transported first component.
For a dependent product, take the function space of
sections of the discrete fibre A(gamma). The transport is

    (Pi_f h)(x') = b_(f,a_f^-1 x') (h(a_f^-1 x')).

The inverse domain action is required BEFORE applying
the codomain action. Identity follows from the two
identity laws. For f followed by g, the preimage of
x'' is a_f^-1(a_g^-1 x''), and the two lifted B
arrows compose to the lift of gf at this preimage.
Hence the two-step transport equals direct transport
pointwise. Dependent evaluation is natural by cancellation:

    (Pi_f h)(a_f x) = b_(f,x)(h(x)).

Abstraction of a natural term on Gamma.A is a natural
section of Pi by this equation, and conversely evaluation
of a natural section is natural. Their beta/eta equations
are ordinary function evaluation and abstraction. These
semantic set-level formulas apply to arbitrary sets,
without an enumeration or finiteness assumption; the
executable calibration enumerates only small finite fibres.

For two natural terms s,t of A, the identity family
over gamma has the singleton value () if s(gamma)=t(gamma),
and the empty value otherwise. Since A(f) is bijective
and the terms commute with its action, it preserves
and reflects equality. Thus the identity family action
is the unique map on the corresponding empty or
singleton fibres. This is discrete identity within
SET-valued types; it does not discard the nontrivial
universe arrows of the ambient groupoid.

For the equivalence-arrow context T with objects
(A,B,p) and squares (u,v) satisfying v p=q u, there are
two distinct decoded types L=El A and R=El B. The term
operation image:L->R applies the actual path p. Its
naturality is exactly the square equation. Unit and
Empty carry their unique actions. Variables are natural
under the lifted environment action by construction.

These rules give a structural induction: for every
well-typed type expression in the grammar L,R,Unit,
Empty,Sigma,Pi,Id with endpoints given by variables
and image, the interpretation in a well-typed
environment is a set action, and every endpoint term
is natural. Lift the base arrow to each new context
by transporting its new variable with the recursively
constructed action. Composition and identity of lifted
arrows follow from the corresponding action laws.
This proves the action properties for arbitrary finite
grammar expressions, including nested dependent types,
not merely the tested expressions. The proof is a
semantic induction; no general substitution/normalization
theorem for a dependent programming language is inferred.

## 2. Integration with the XXXIX-E eliminator

For any such motive P over T, the action on k_t from
the reflexive triple to t is now determined by the type
syntax, not an enumerated input table of arbitrary
bijections. Given a natural reflexive branch d with
parameter action Q, the formula of XXXIX-E remains

    J_d(t,x) = P(k_t)(d_(r t)(x)).

The previous proof of strict reflexive beta and
naturality applies. In particular it can compute a
dependent product motive, not only an element or a
graph pair. In the new grammar consider the motive

    Pi (x:L). Sigma (y:R). (Id_R(p(x),y) -> R).

The inner function domain is empty or singleton
depending on x,y,p. The reflexive branch sends x to
(y=x, constant function at x). Under the contraction
k_t the target branch sends x to (y=p(x), constant
function at p(x)). Transport must reindex the actual
inner domain as well as its output. This is a concrete
path-sensitive dependent motive with nonconstant fibre
sizes. The branch is natural under simultaneous
endpoint permutations; the structural action gives
naturality of its extension. For the simpler graph
motive Sigma(x:L).Sigma(y:R).Id_R(p(x),y), use the
branch (x,x,()) with source-element parameter x.
Both are checked in the executable experiment.

## 3. Two distinct Pi transport failures

Take a two-element source and target, p=id, and a
square to q=swap with u=swap and v=id. Then v p=q u.
The ordinary function h=id:L->R is transported to
swap by the correct formula. Merely postcomposing
h with v leaves id and violates evaluation naturality:
at x=0 the new input is 1 but the required output
is 0. Thus even a well-typed output-only rule fails
the dependent action contract.

For the nested product motive of section 2 the same
square can make old-index reuse ill typed. At p=id
the tuple of pairs (y=x, function on the singleton
with output 0) is a valid product value. At q=swap,
the same y=x no longer equals q(x); the inner
domain is empty, so the old one-entry function table
has the wrong type. Actual reindexing and transport
give a well-typed value at q. This illustrates why
transport cannot be implemented by reusing arbitrary
function table indices.

Finally, cardinality equality is not type equality.
The term checker rejects applying image to a variable
declared at R instead of L, even when their decoded
sets happen to have equal cardinality or identical
integer encodings. Source and target are separate
type syntax in the fragment.

## 4. Executable structural calibration

structural_actions.py independently constructs the
same finite equivalence-square groupoid as XXXIX-E
(9 triples, 129 arrows). Its type grammar uses
absolute binder levels, recursively checks the types
of variable and image terms, and interprets each
dependent type at an actual environment. It computes
transport by recursion on type syntax. Pi transport
enumerates the finite target domain, pulls back each
input by the inverse square, and evaluates the old
function at that input before moving the dependent
result. It checks both source and target membership.
No per-type action table is provided. The executable
uses finite explicit function tables and tuple
ordering; these are implementation choices, not
an assertion of definitional extensionality in
general dependent type theory.

Local execution with assertions enabled:

    141 identity, 34821 composition, 3330 evaluation checks
    3 reflexive J, 257 graph J naturality checks
    3 dependent Pi J beta, 129 Pi J naturality checks
    output-only Pi transport fails evaluation; dependent index reuse fails typing
    wrong-source universe transport rejected statically

The composition tests enumerate each element of
six selected closed type expressions at each
composable square pair (also checking inverse action
on every single square). The evaluation checks
cover each function and source input of the two
selected product types on every square. Empty sums
and empty products are included; the latter have
exactly one function. The two J examples test the
particular natural branches, not arbitrary syntax of
terms and proofs of naturality. Counts supplement the
structural proof; they are not a proof by finite testing.

The script is a calibration with assert-based checking
on generated ASTs and trusted context data; it is not
a hardened type checker, and the finite enumeration
does not scale to general dependent products.

## 5. The next genuinely higher obligation

The new construction avoids the action-table premise
for these type formers, but the local types are still
sets, and the universe of set codes is a groupoid.
Increasing the number of local type constructors cannot
by itself overcome the truncation barrier of XXXIX-C.

For groupoid-valued A, transport is an equivalence of
groupoids rather than a strictly invertible bijection.
In the Pi rule one needs a chosen inverse input together
with unit/counit paths, and dependent functions are
sections with coherence along vertical arrows. Evaluation
at the transported input uses that unit, rather than
literal cancellation; the Id action carries actual
arrows, not a singleton token. At the next level the
coherence itself must transport under natural
isomorphisms of equivalences. This is where the
strict structural formula needs a genuinely higher
replacement.

A useful next target is an explicit groupoid-valued
dependent product calibration using the adjoint inverse
and square data of XXXIX-B, with evaluation naturality
and coherence under changes of inverse choices. This
should expose which equations are judgmental and which
are higher paths, before considering a uniform
syntactic generalization. Neither the finite action
grammar nor this next proposed calibration is a
construction of a cumulative univalent universe.
The actual marked observation integration and native
comparison realization remain open.

## Verification

Exact preceding run 47666317406 at 682a9740 passed
191/191 Narya outcomes and 0/180 Narya layout violations.
Apply four exact Ruff layout hunks and fix the extra
blank line after the imports in universe_action.py.
The new script was run locally with Python 3.13 and
its exact committed blob checked against the tested
bytes. New Python lint and combined-head CI remain
pending. No native declarations, axioms, holes or
test expectations changed.
