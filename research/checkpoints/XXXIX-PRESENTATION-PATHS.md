# XXXIX-J — Total-context equivalence and the presentation-universe obstruction

Same PR #8. Continue XXXIX-I, but do not repeat its finite
groupoid calculus at another truncation level. The purpose here
is to specify a dimension-uniform interface for dependent action
and test a new obstruction at the boundary between ordinary
univalence and our guarded observation representation.

## 1. A uniform semantic interface

In an ambient locally cartesian closed infinity-category K
with the needed size bounds, a dependent context is an arrow
p:E->Gamma. A change of dependent context is a homotopy
commuting square with equivalences F:Gamma->Gamma' and
K:E->E'. The square is homotopy cartesian because its
horizontal maps are equivalences. In particular it induces
equivalences of the homotopy fibres, with coherence on
generalized inputs. A bare equivalence E~E' without the
specified base square is NOT this interface.

For a further family B->E and its related family B'->E',
the following constructors preserve the interface:

* Sigma: postcompose the projections. The required base
  square is the pasted square.
* Pi: pullback along F of Pi_(p') B' is equivalent to
  Pi_p(K^*B') by the Beck-Chevalley comparison for the
  homotopy cartesian square. Indeed, for arbitrary T over
  Gamma, maps from T to either side are identified by the
  two dependent product adjunctions and the cartesian
  square. This is the dimension-uniform semantic form of
  the weak inverse and counit calculation of XXXIX-G/I.
  Evaluation is compatible by the definition as a mate;
  on a chosen model it need not be literal equality.
* Id: over E x_Gamma E use the relative diagonal of E.
  The equivalence square induces equivalences on the
  endpoint pullbacks, hence on the identity fibres,
  preserving reflexivity. Transport of a dependent motive
  uses the based identity contraction, as in XXXIX-C.

These operations are functorial on coherent equivalence
diagrams by composition of maps, functoriality of limits,
and the natural adjunction comparisons. No truncation
bound or enumeration of higher cells is required. They
are semantic consequences of the assumed LCCC and
homotopical identity structure, NOT syntax generating a
homotopical LCCC. In particular they do not supply a
computational universe. A proposed syntax must implement
dependent pullback, these comparisons and their action
on terms, with stable substitution and chosen computational
laws. One cannot simply treat semantic equality of maps
as its conversion algorithm (XXXIX-D).

The broader issue of generating coherent equivalence
transport from type syntax is closely related to univalent
parametricity. Tabareau, Tanter and Sozeau's The Marriage
of Univalence and Parametricity (arXiv:1909.05027) works
with equivalence and coherence data; Trocq (2024) also
investigates proof transfer with or without univalence.
We do not claim that the above interface invents such
transport. A proof-transfer construction in a host
theory is not itself a computational foundation for that
theory.

## 2. Two different equivalence notions for an observation object

Recall the external signature H(X)=O x R X in K=E/S,
and the final H-coalgebra (Z,gamma) of XXXIX-C. For this
section we assume the coherent coalgebra category and
its finality, not a native realization.

Consider the maximal infinity-groupoid of H-coalgebras,
and its forgetful map to the core of K. Over an underlying
equivalence e:X~Y, a structure h:X->H X can be transported:

    e_*h = H(e) h e^-1 : Y -> H Y.

The counit of e and functoriality of H supply the
coalgebra comparison (e_*h)e ~ H(e)h. Different adjoint
inverse presentations are coherently equivalent. This
is conjugation on the structure space Map(X,H X); the
coherent formulation is the functor on the core of K
using conjugation, not a claim of judgmental inversion.
It works for any endofunctor H, not just our marked one.

For two FIXED structured objects (X,h), (Y,k), their
equivalence space is

    EqCoalg((X,h),(Y,k))
      ~= sum_(e:Equiv_K(X,Y)) Path(k e, H(e) h).

Indeed the right side is the coherent morphism square
with invertible underlying map. Such a square has
an inverse by inverting e and pasting its comparison;
equivalently equivalences of these coalgebras are detected
on the carrier. This is the structure identity principle
for this presentation, if interpreted in a universe that
already has the corresponding univalence. It is not
ordinary univalence for the carriers after forgetting
their chosen structures.

Finality has a sharp consequence: the space of structured
self-equivalences of (Z,gamma) is contractible, since
every endomorphism of a final coalgebra is equivalent to
its identity. But the space Aut_K(Z) of underlying
self-equivalences need not be contractible. For instance,
for the stream signature O=Bool, R=id in Sets, the
underlying stream type admits a root-bit swap fixing all
later observations. It is bijective, but fails the
root observation equation of a coalgebra map.

Thus interpreting universe paths between observation
presentations solely as coalgebra equivalences cannot
give univalence for their BARE decoded carriers. It
loses bare equivalences even in the set-valued case,
irrespective of our earlier higher truncation barrier.
A universe of structured objects may correctly classify
STRUCTURED equivalences; it is the conflation with bare
type equivalence that is invalid.

## 3. Final structure space: exact size of the missing data

Let Final_H be the full core of final H-coalgebras.
It is contractible if inhabited: any two final objects
have a contractible space of maps, all equivalences.
Let FinalStr(X) be the homotopy fibre over X of the
forgetful map Final_H -> core(K). This is the space of
final coalgebra structures on the specified carrier,
including the identification with X. Equivalently,
under the coherent conjugation description it is the
subspace of Map(X,H X) consisting of final structures.

Fix (Z,gamma). Then

    FinalStr(Z) ~= Aut_K(Z).

Proof: the homotopy fibre is the space of final objects
with an equivalence of their underlying carrier to Z.
The base Final_H is contractible, so the fibre is
equivalent to the space of self-equivalences of Z.
The equivalence sends e to the conjugate structure
e_*gamma. Conjugation keeps finality, since the
resulting structured equivalence transports the
universal property. Conversely the unique coherent
equivalence from (Z,gamma) to (Z,k) recovers the
underlying e. The choices and their comparisons have
contractible fibres. This is an equivalence of spaces,
not a quotient by homotopy classes.

In particular if Aut_K(Z) has a nontrivial connected
component (other than the identity component), no
structure on Z which is final can be invariant under
every bare equivalence. More generally a coherent
choice of final structure on the entire equivalence
component of Z, natural under every bare equivalence,
would split the forgetful map from the contractible
Final_H to that component. A retract of a contractible
space is contractible, so this is impossible whenever
the component is noncontractible, including higher
automorphisms invisible to connected components.
The argument concerns natural selection, not existence
of an individual final structure on each carrier.

This gives a concrete design distinction:

* Bare type code: universe identity must include ALL
  equivalences of its decoded type.
* Observation presentation: identity includes preservation
  of its chosen observations, or transports that structure
  by conjugation to a DIFFERENT presentation.
* A fixed signature H alone cannot turn the second
  identity into the first. In particular one cannot add
  a final-coalgebra presentation as automatically
  invariant proof-irrelevant metadata on each bare type.

It is permissible to use an observation representation
as an implementation of a bare type, provided the
implementation either supports arbitrary underlying
equivalences without requiring fixed observations, or
proves the necessary invariance with transported
presentation data. This result does not rule out such
a calculus, nor does it rule out univalent universes of
structured objects.

## 4. The local syntactic obligation is exactly equivalence induction

A separate issue is how the bare universe obtains a
computational identity rule. In ordinary intensional
dependent type theory with Sigma and Id, fix A:U and
consider the pointed family

    E_A = sum_(B:U) Equiv(A,B),   centre=(A,idEquiv).

By the fundamental theorem of identity types, a contraction
of this total type at the centre is equivalent in
inhabitation to univalence at A (for the canonical
idtoequiv map). Briefly: the total based path family
sum_B Id_U(A,B) is contractible by J. The map over U
induced by idtoequiv is an equivalence on total spaces
exactly when it is fibrewise an equivalence, so when
E_A is contractible it yields univalence, and conversely.
No new universe axiom follows from this restatement.

For a proposed equivalence eliminator EqInd with a
dependent motive P(B,e) and branch at idEquiv, the
contraction is obtained by taking the motive
Id_E_A(centre,(B,e)) and reflexive branch. Conversely
a contraction transports an arbitrary branch to every
(B,e) using existing J, with reflexive computation
only as strong as the chosen contraction's computation
at the centre. To obtain judgmental beta one must
actually implement that computation. This is the
classical equivalence induction characterization,
see HoTT Book Corollary 5.8.5 and agda-unimath's
foundation.univalence. Our use is as an acceptance
test for a new LOCAL rule, not a derivation from the
marked observation machinery.

In particular no amount of deriving Sigma/Pi/Id
equivalence actions under already-supplied coherent
universe arrows discharges this obligation. Nor can
contractibility of the FINAL structured core be
substituted for contractibility of E_A: they classify
different equivalences. The proposed next syntax
needs an actual construction of a bare equivalence
singleton contraction and dependent elimination,
or an equivalent local rule justified independently
of a pre-assumed univalent universe.

## 5. Finite executable counterexample to a fixed presentation rule

presentation_paths.py uses Sets over the two-element
base of levels 0 and 1. The signature is

    H(X)_0 = Bool,
    H(X)_1 = Bool x X_0.

Here R(X)_0=1 and R(X)_1=X_0 is a right adjoint
(the left adjoint sends Y to (Y_1,empty)); this is a
well-founded special case of the abstract observation
signature, not the full marked cube functor. Its final
carrier Z has two elements at level 0 and four at
level 1, encoding a root bit and child. For any
structure on Z the unique morphism to the canonical
final structure is its decoder: at level 0 read its
local bit, at level 1 read its root bit and decode its
child at level 0. The structure is final iff this
decoder is bijective. One direction follows from
uniqueness of final objects; the reverse follows
from the decoder being an isomorphism of coalgebras.

The experiment enumerates all 2^2 * 4^4 = 1024
structures, finds 48 final ones and 48 bare carrier
automorphisms (2! * 4!). The conjugation orbit is
exactly the set of final structures, with decoder
of the e-conjugate equal to e^-1. For every pair of
final structures it enumerates all bare automorphisms
and verifies that exactly one preserves the coalgebra
structure, given by the two decoders. It also checks
the complete conjugation composition law on those
structures.

A relative negative probe fixes level 0 and the
level-1 root-zero subset pointwise, and swaps the
two root-one states. This preserves the root bit
but changes the child, so it is not a morphism of
the fixed final structure. It IS an isomorphism to
the conjugate structure. The subset is a designated
boundary of this finite test, not a native cubical
boundary; the probe shows why keeping some boundary
values fixed does not suffice for preservation of
all observation operations.

Actual local Python execution:
    1024 structures; 48 final structures; 48 bare automorphisms
    110592 conjugation laws; 2304 final pairs; 110592 candidate maps
    one structured equivalence per final pair;
    fixed-boundary bare path changes child

The finite counts are independent of the higher-space
argument, which is semantic and not mechanized.
The experiment is not a new universe kernel.

## 6. Research decision and next test

Stop treating the observation presentation as a candidate
bare universe identity by default. Keep the local inner
identity calculus and the presentation calculus distinct
until a precise construction connects them. At the next
checkpoint, investigate a concrete local equivalence
induction rule via relative type gluing with explicit
boundary substitution, and compare it to existing
computational univalence rules. In particular a glued
type that merely gives the right endpoint equivalence
is insufficient unless arbitrary dependent motives over
its path admit the appropriate contraction and reduction.
Do not assume gluing or equivalence induction and then
advertise the resulting theorem as an independent proof
of univalence. A useful implementation target is a
finite typed syntax of gluing with both positive
dependent-elimination and negative boundary tests;
a general soundness/normalization proof remains open.

Background references:
- https://arxiv.org/abs/1909.05027 (univalent parametricity)
- https://link.springer.com/chapter/10.1007/978-3-031-57262-3_10
  (Trocq)
- https://unimath.github.io/agda-unimath/foundation.univalence.html
- https://unimath.github.io/agda-unimath/foundation.fundamental-theorem-of-identity-types.html
- https://arxiv.org/abs/2102.06275 (The Univalence Principle)

## Verification

Exact preceding run 47669086599 at e6ad4275 passed 191/191
pinned Narya outcomes, with 0/180 Narya layout violations.
Lint reported PLR1704 in varying_pi.py and three Ruff
formatting hunks. Rename check_section's shadowed parameter
and apply those exact layout hunks; no semantic change.
The new script was actually run locally, with its SHA-256
Git blob checked against the committed bytes. New exact-head
CI and Python lint remain required. No native declaration,
axiom, proof hole or manifest expectation changed.
