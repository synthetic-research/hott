# XXXVIII-B — Relative observation requests and direct assembly

Continuation of XXXVIII-A on PR #8 from merged main a7d1446 (#6).
Originally prepared in PR #9, then consolidated into #8 at the
owner's request. The theorem is stated for arbitrary supplied
terminal local families and does not depend on native changes
from XXXVIII-A.

## 1. Factor the marked endofunctor

Use the presheaf slice E/S and the notation of
XXXVII-MARKED-AXIS-COALGEBRA.md, sections 2, 7 and 9.
All types of local inputs and the child base are fixed
by the state and marked input, not by the missing witness.
The two local tuple families T_R,T_L live over I_R,I_L
with projections q_R,q_L to M_S. The child input I_C has
projection q_C to M_S and c:I_C->S.

Write
    L = Pi_(q_R) T_R x Pi_(q_L) T_L,
    O = j_* L,
    R = j_* Pi_(q_C) c^*.

The old functor H(X)=j_*(L x Pi_(q_C)c^*X) is canonically
isomorphic to O x R X, since j_* preserves products.
All these products and adjoints are in the stated slices.

Crucially R is a right adjoint, not just a limit-preserving
functor. Its left adjoint is
    D = Sigma_c q_C^* j^* : E/S -> E/S.
Here j^* takes a presheaf on el(S) to its marked context
on el(M_S), q_C^* is pullback along the input projection,
and Sigma_c is the dependent sum (postcomposition of
the resulting object over I_C with c). The adjunction is
the composite of the three standard adjunctions:
    Hom(D A, X)
      = Hom(q_C^* j^* A, c^* X)
      = Hom(j^* A, Pi_(q_C) c^* X)
      = Hom(A, R X).
These are natural bijections, not judgmental equalities.
For an object A over S, D A represents one marked child
request, with the original generalized context and actual
input retained, but now lying over the child state.
The base transition is precisely c, so dependent child
inputs are not replaced by independent vertex choices.
D preserves monomorphisms: j^* is precomposition, q_C^*
is pullback, and Sigma_c leaves the underlying morphism
unchanged. This fact is essential for the relative result.

## 2. Product normal form and productive observations

Define Z=product_(k>=0) R^k O in E/S.
Because R preserves products,
    O x R Z ~= O x product_(k>=0) R^(k+1) O ~= Z.
The structure map out:Z->O x RZ takes the zeroth
component and shifts the remaining components via the
product preservation isomorphism.

For any coalgebra gamma:P->O x R P, write its components
as o:P->O and t:P->R P. Define
    f_0=o,
    f_(k+1)= R(f_k) o t
(where the infix o denotes composition here).
Then f_k:P->R^k O and f=<f_k>:P->Z is a coalgebra
morphism by these component equations. Every morphism
must have the same components, by induction on k;
therefore Z is final. This also identifies the finite
final-sequence approximants H^m 1 with the product
over 0<=k<m of R^k O, with truncation as projection.
No equality reflection or general syntactic coinduction
rule enters this external proof.

The adjunction gives an alternative exact description:
    Hom(A,Z) ~= product_(k>=0) Hom(D^k A,O).
Unpack the local observation adjunctions as well. For
d in {R,L}, let
    W_(d,k)(A) = q_d^* j^* D^k A   (over I_d).
Then
    Hom(A,Z) ~= product_(d,k) Hom_(E/I_d)(W_(d,k)(A),T_d).
A section of the final object is thus equivalent to
a natural answer for every finite child-request sequence
and one terminal local observation request. This is not
a quotient of sequences by observational equality. The
product is the actual external representation.

The coalgebra transition t has transpose tau:D P->P.
The transpose of f_k is the finite computation
    h_0=o,
    h_(k+1)=h_k o D^k(tau): D^(k+1) P -> O.
Equivalently h_k applies k transitions followed by the
local observation. This follows by the naturality of
the iterated adjunction. There is no recursive inspection
of f, and the fuel decreases even when the generalized
dimension of a child request does not. In particular a
fresh marked field may be obtained from a degenerate
extension of a current cell and leave its residual
dimension unchanged. The old native TraceDepth evaluator,
which consumes an actual axis per child, does not
enumerate all of these requests.

The section's local maps are natural in the *whole*
presheaf of requests W, not merely in a list of global
inputs. Hence this normal form retains substitutions,
permutations and dependencies in the marked context.
This is still an external construction: existence of
a natural map is not a terminating type-checker for
arbitrary descriptions of such maps.

## 3. Relative assembly theorem

Let i:B->A be a monomorphism in E/S and let b:B->Z be
a prescribed partial witness. This includes a complete
relative cubical boundary: take A a representable cube
over S and B the union of its chosen marked faces.
It also includes families of such problems over parameters,
whenever given by such a subobject.

For each d,k, let b_(d,k):W_(d,k)(B)->T_d be the
corresponding local answer. The exact relative extension
problem is
    W_(d,k)(B) -- b_(d,k) --> T_d
          |                     :
          | W_(d,k)(i)           :
          v                     :
    W_(d,k)(A) -- a_(d,k) --> T_d.
Each left map is a mono in E/I_d by section 1 and
preservation of monos under j^*, q_d^*. It is computed
from the base, input and child transitions, not from a
hypothetical missing interior.

A family of actual extensions a_(d,k) yields a unique
map a:A->Z with these observations and a i=b.
Conversely each extension a gives this family of local
extensions. This follows by naturality of the above
Hom bijection in A: restriction along i corresponds
exactly to precomposition with W_(d,k)(i). In particular
the correspondence is a bijection of sets of extensions.
No outer equality of separately constructed completed
witnesses is required. The boundary is retained in the
domain of each local request, and assembled data agree
on it by the defining restriction equations. This is an
explicit external reduction to nonrecursive local
extension problems, with no assumption of an already
filled child of Z.

If operations for extending the local answers along the
indicated request monos are supplied, the construction
assembles a relative witness. To have a uniform operation
under parameter substitution, those choices must themselves
be compatible with reindexing of requests; arbitrary
stagewise choices or countable choice alone do not
supply this extra computational coherence. We are not
claiming that an arbitrary presheaf is injective on monos,
or that arbitrary homotopical types have all boundary
fillers.

For the particular terminal-valued local families, no
such choice is needed: a_(d,k) is the unique map to T_d.
It restricts to b_(d,k) because T_d is terminal in E/I_d.
In this case each finite observation request is answered
by the local canonical tuple after a finite number of
child-state transitions. Assembling all these answers
gives a natural extension over the prescribed boundary.
This is the product-normal-form version of the terminal
final-coalgebra argument, and gives a direct relative
assembly algorithm at the level of interpreted observations.

In the forward/backward combined signatures, T_d is the
actual complete tuple, including both transport/lift and
comparison-code data, and c is the child-state map from
section 4 of the XXXVII note (BackwardChoice in the
backward direction). Under the conditional interpretation
and the direct local terminality calculation of XXXVIII-A,
these are terminal local families. In particular the
extension applies to C_+,C_- in that proposed model.
It does not imply all native equalities or provide a
closed Narya term of ComparisonDiagonalLifts.

## 4. Native calibration: canonical terminal trace values

The previous native development has TraceInput, trace_end
and trace_value in comparison/recursive_tuple_trace.ny.
It proves that terminal evaluations agree for two given
native interiors. This checkpoint uses the existing
boundary contraction instead to compute a canonical
terminal tuple from the prescribed boundary and complete
trace input alone. No interior, same-depth filler, unit
or new equality axiom is an input to that computation.

The module comparison/canonical_trace_tuple.ny adds:
- trace_tuple_centre, which uses only trace_end and
  boundary_contraction_n of LocalTupleFamily;
- trace_tuple_centre_agrees, showing that the evaluation
  of any supplied actual native interior equals this
  centre by the existing local contraction;
- trace_tuple_centre_child, testing the successor equation
  against the exact decorated child map and shifted
  boundary, with the full parameter grid retained;
- four actual comparison specialisations of the centre.

This is an internal canonical-answer interface for the
already represented class of finite traces. The candidate
declarations are expected-accept and require pinned CI.
It is not a proof that their evaluations exhaust native
higher observations, nor a decoding operation from
canonical answers to native codata. In particular the
native trace index consumes existing axes and does not
realise the full demand object D^k A of section 2.

## 5. What remains for a computational foundation

The missing primitive is now more specific: a typed
representation of the generalized request contexts (the
marked child extension D), together with a relative
assembler interpreting natural finite-request answer
families as higher objects. Its introduction rule should
be driven by prescribed partial data, with an observation
beta law that computes by the request transition. The
substitution laws should be proved on request syntax.
Productive evaluation of an individual finite request
is easier than decidable conversion of all functions
on requests; do not identify the two.

The external representation is not by itself a new
native calculus, a proof of eta, or a consistency or
canonicity theorem. Finality/uniqueness of the result
is a semantic property here, not an additional conversion
rule. A comparison with the edge-tagged nonfinal
interpretation (PR #8) must account for whether a typed
assembler is allowed to forget hidden data at prescribed
faces. The next constructive investigation should focus
on fresh-axis request generation and the actual boundary
type of the decoder. A proof requiring an already
inhabited native output or an assumption equivalent to
ComparisonDiagonalLifts would be circular.

Related background: final coalgebras as limits in
Kolomatskaia and Shulman, *Displayed type theory and
semi-simplicial types*, MSCS 35 (2025), e34,
https://doi.org/10.1017/S096012952510025X.
The product normal form and relative marked-demand
calculation above are elementary applications of the
adjunctions of our proposed marked functor; no novelty
claim or attribution of this particular construction
to displayed type theory is made.

## 6. XXXVIII-C — fresh and present request schedules

The consolidated run 47656414444's lint job 146103751890
reports E0300 at three occurrences of CompatibleSectionFamily
in canonical_trace_tuple.ny. The old #9 lint gave the same
diagnostic. Add its explicit declaring import observation_families.
No changes to the theorem or expected outcome. The check job
was still running at preparation.

### Explicit generalized request contexts

To make D^k concrete, write r=k+1 for k child requests followed
by the marked local request. At residual dimension m an element
of W_(d,k)(A) is a chain with initial element a in A(m+r),
together with k dependent child inputs at dimensions
m+r-1,...,m+1, and a local input at m. At each step the
input's projection is the current marked base and the next
base is c of that input. This is just the elementwise formula
for Sigma_c q_C^* j^*, iterated, then q_d^* j^*.
For a residual substitution beta:l->m, restrict a along
beta+id_r, the first child input along beta+id_(r-1),
and successively the remaining inputs along the indicated
extensions, ending with beta on the final local input.
Naturality of q_C,c,q_d makes the whole restricted chain
well typed. The identity and composition laws follow from
the same laws for these extended substitutions and the
presheaves. This is typed data with an actual chain of
dependent inputs, not a list of independent indices.

For A a representable y_(n,s) the underlying initial
element is a substitution alpha:m+r->n (and its prescribed
base restriction). Split the last r input variables from
the residual m. Since C is semicartesian, the occurrence
of each marked input variable in alpha determines a
partial injection J from the r marked indices to the n
output positions. Remove the |J| occupied output positions.
The remaining ordered output list beta:m->n-|J| contains
only constants and residual distinct variables. Conversely
insert each marked variable in its J-position and leave
beta's entries in order. These constructions are inverse.
Precomposition by gamma+id_r preserves J and replaces beta
by beta gamma. Thus for every r, not just r=1, the marked
restriction of a representable is a coproduct of
representables indexed by partial injections:
    (D_cube^r)^* y_n ~= sum_J y_(n-|J|).
Here D_cube adds a last cube coordinate and is not the
dependent request functor D. In the slice the corresponding
representables have base restriction along the insertion/
degeneration map (with residual identity), just as for
the one-mark decomposition of XXXVII-I. Child/local input
fibres lie over these summands; they need not themselves
be representable, finite, or freely generated at the top
cell. This distinction rules out checking just generic
top-dimensional input values.

A marked variable absent from J is a fresh-axis request;
one present in J selects an original axis. In particular
arbitrarily long fresh-only chains occur already at n=0.
Residual maps cannot change J, but can replace residual
coordinates by constants. If B is the union of prescribed
faces (i,e) of y_n, alpha factors through B exactly when
at least one prescribed output i is the constant e in
alpha. In the J-summand the occupied output positions
cannot meet that condition. For the other positions,
membership is the corresponding face-union predicate on
beta. Thus W_(d,k)(B) inside W_(d,k)(A) has an explicit
boundary test on the initial substitution, independently
of the missing interior or the later input choices.
This membership is stable under residual substitution.
Its complement is not: a residual variable can become
a prescribed constant. A decoder cannot treat interior
and boundary as unrelated presheaves.

### Relative decoder criterion with a crossing law

For a representable with prescribed face union, an
answer rule on each generalized request may dispatch on
the decidable membership test above. Use the prescribed
answer if on B and a proposed local answer otherwise.
The resulting function is natural if and only if it
satisfies the following remaining tests, in addition
to the given boundary answer's naturality:
  (i) interior to interior restrictions commute with
      the proposed answer;
  (ii) interior to boundary restrictions of that answer
       equal the prescribed answer at the restricted
       request, in the actual dependent local fibre.
Boundary to interior is impossible. This follows by
exhausting the cases for each residual substitution.
The criterion is necessary and sufficient at each k,d,
and the relative assembly bijection of section 3 then
gives an external decoder preserving the prescribed
boundary literally as a map. It does not require
equality of whole completed higher witnesses. For
terminal local families both tests hold by uniqueness,
using their unique sections. For nonterminal families,
including a prospective tagged interpretation, the
crossing law cannot be omitted. Resetting hidden data
on the complement alone is not generally natural.
This is a typed external decoder criterion, not a
native constructor or a decidable checker for arbitrary
answer functions.

### Native mixed schedule calibration

New comparison/mixed_observation_requests.ny uses two
internal mark constructors and an inductive RequestPlan.
Present steps select the outermost existing axis via
present_cell / present_cell_actual; fresh steps take
the degenerate complete cell (r,r,rel r) and, when
evaluating a supplied witness, (w,w,rel w). In particular
degeneration is of the *whole prescribed boundary state*
rather than of chosen vertices. At each step the
DirectFreshParam type carries the complete dependent
parameter grid over that cell. direct_interchange and
dec_apply_n give the same base transition for request
construction and actual witness evaluation. Local
terminal requests use complete compatible tuples,
and child requests use the actual forward/backward
paired child maps with their inverse-image paths.
The internal schedule length decreases even when the
boundary dimension is unchanged. request_centre
computes the answer with no native interior input;
request_centre_agrees uses local contraction to compare
with an existing native evaluation. fresh_request_depth
checks the unchanged dimension at any internal fuel.
Four specialisations use the actual cell observation maps.
This is a candidate native calibration pending pinned CI.
No new axiom, hole, or altered expected outcome.

Scope: these schedules consume outermost present axes
in order, and introduce fresh degenerate marks. They
do not yet compile every partial injection with arbitrary
residual substitutions into native request syntax, or
assemble a native witness from the resulting answers.
The external factorisation is a guide for that step.
One must validate the crossing law and all native
higher comatch reductions, or specify an independent
stratified calculus where the decoder is a genuine
introduction rule. Semantic uniqueness cannot be used
as a substitute for this computation.
