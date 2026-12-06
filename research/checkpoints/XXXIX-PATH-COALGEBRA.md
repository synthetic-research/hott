# XXXIX-C — Paths of guarded observation objects, uniformly in inner dimension

Same PR #8. This checkpoint gives an infinity-categorical identity
construction for the external observation representation and a
computable algebraic calibration. It does not propose simplicial
sets as the required syntax of the intended prover. The aim is
to extract a precise obligation for any independent computational
inner identity mechanism. Neither native realization nor a new
univalent kernel is claimed.

## 1. A coherent marked adjunction exists externally

Let E = Fun(C^op, Spaces), with C the same small binary
semicartesian observation category. All limits, pullbacks,
products and adjunctions in this note are infinity-categorical
unless explicitly called strict chain operations. Use sufficiently
large size levels for the products and universe of spaces.
Let S be a base and M precomposition with addition of one marked
coordinate. M has a right adjoint M_* (right Kan extension) and
preserves limits. On the slice over S it has right adjoint

    j_* Y = S x_(M_* M S) M_* Y

for Y -> M S, by adjunction and the pullback universal property.
For child input q:I_C->M S and child-base map c:I_C->S,
take

    D = Sigma_c q^* M_S
    R = j_* Pi_q c^* .

Here M_S acts on slice arrows by M; Sigma is postcomposition,
and Pi is dependent product in the locally cartesian closed
presheaf infinity-topos. These coherent adjunctions compose
to D left adjoint to R. In particular R preserves limits and
D preserves pullbacks: M_S and q^* do, and Sigma_c changes the
base of a pullback square without changing its underlying
pullback. This justifies the coherent adjunction for the
abstract signature without inferring it from the old Set model.
The existence and identification of the ACTUAL comparison
input and local maps in this model remain separate obligations.

## 2. Final observation object and its derived path signature

Write K=E/S, H(X)=O x R X, with products in K. Let

    Z = product_(k>=0) R^k O.

The product projections give o:Z->O and t:Z->R Z,
with (o,t) an equivalence by preservation of products by R.
This is final among coherent H-coalgebras. For clarity, the
mapping space from a coalgebra (X,a,b) to Z is the space of
a sequence f_k:X->R^k O, a path f_0~a, and paths
f_(k+1)~R(f_k)b for all k. This follows by expanding the
homotopy equalizer defining the coalgebra morphism square
into product coordinates. The space for each finite initial
segment is contractible: extending by the next map with a
path to its specified value is a based-path space. Taking
the inverse limit of the contractible spaces gives a
contractible mapping space, without identifying their chosen
points by literal equality.

Now set B=Z x Z in K. Its two projections are e_0^L,e_0^R
when viewed as endpoints in Z; write pi_L, pi_R for them.
There is a shared child transition t_B:B->R B given by
(t pi_L,t pi_R) and R's product comparison. Define a functor
on K/B by

    R_B(X -> B) = B x_(R B) R X -> B.

It is a right adjoint: its left adjoint sends Y->B to
D Y -> D B -> B, using the mate of t_B. The derived local
path family is

    L = B x_(O x O) O -> B,

where the base map uses (o pi_L,o pi_R) and the other map
is the diagonal of O. This denotes the homotopy-dependent
identity family of local observations; it is not a strict
equalizer. The derived path signature on K/B is

    H_path(X) = L x_B R_B X.

For each k let o_k:Z->R^k O denote the product projection
(equivalently o_0=o, o_(k+1)=R(o_k)t), and define

    L_k = B x_((R^k O) x (R^k O)) R^k O.

The map from B uses the two o_k endpoints, the other is
the diagonal. Since R preserves pullbacks and products,
R_B L_k is equivalent over B to L_(k+1): applying R to
the pullback defining L_k and then pulling back along t_B
gives exactly the next pair of observation endpoints.
Thus iterating R_B on L gives the L_k.

Products of the diagonals are the diagonal of the product.
It follows that, in K/B,

    Id_Z = (Z --diagonal--> B)
         ~= product_(k>=0 over B) L_k
         ~= final_coalgebra(H_path).

More explicitly, a section of this identity family over
endpoint maps x,y:X->Z is a coherent path between x and y.
Its data are paths between their local answers at every
finite marked request, with all dependence and naturality
built into R^k and the slice. This is not equality of
raw pointwise tables. The resulting path coalgebra has a
local path observation and a child path at the paired
actual child base. Projection to each endpoint commutes
with the two respective child observations by construction.

This derivation is uniform: apply the same construction
to H_path in K/B, then repeat for parallel path witnesses,
at any finite identity iteration. It gives a derived
observation signature for inner identity at every level
without introducing a separate comatch arity for each
inner dimension. It is a semantic reduction of inner
paths of these particular observation objects, not a
construction of spaces from the observation functor.
Dependent path induction is still the semantic based
path contraction: the total based identity family over
the target is equivalent to the reflexive context, and
transport of a motive along that equivalence gives J.
To obtain judgmental beta and substitution in a kernel,
one needs chosen computational paths, contractions and
motive actions, not just these equivalences.

## 3. A truncation barrier (and why this is not yet a foundation)

If O is n-truncated in K, so is R^k O for every k:
Map(X,R Y) is Map(D X,Y) by adjunction, which is
n-truncated whenever Y is. Products of n-truncated
spaces are n-truncated, so Z is n-truncated. This is
true for every n>=-2, including the terminal-local
case from XXXIX-B. Hence the cofree observation
construction cannot GENERATE arbitrary inner homotopy
from set-valued or terminal local answers. Its
unbounded request depth is not unbounded homotopy
dimension. In particular replacing the old native
comparison object by a terminal-local observation
object cannot itself account for a nontruncated
univalent universe.

Conversely, it can RETAIN unbounded homotopy that is
already present in its local object; for example the
constant-child signature R(X)=X x X gives a product
indexed by all finite binary words. If O is a pointed
space with nonzero homotopy in every positive degree,
the root projection has a section (use the basepoint
elsewhere), so Z has nonzero homotopy in every degree.
The general case need not have such a section.

The ambient presheaf infinity-topos already has semantic
univalent universes under the standard size hypotheses
(Shulman's strict-universe theorem provides a model of
type theory for Grothendieck infinity-toposes).
Thus the mere existence of a univalent semantic model
is not the research objective; nor is the observation
product an alternative proof of computational univalence.
The remaining problem is a syntactic and operational
representation of inner paths and the universe with
dependent elimination, substitution and effective
conversion. A claim that the marked observation
structure alone constructs higher identity would
contradict the truncation barrier above.

## 4. Executable uniform algebraic calibration

path_coalgebra.py implements a single unbounded
nonnegative chain complex over F2, with three generators
a,b,c in every degree. d(b)=a in the preceding degree,
d(a)=d(c)=0, d_0=0. The third generator is a cycle
which is not a boundary at every degree; hence the
homology is nonzero in every degree. Dold--Kan gives
a simplicial abelian group with these homotopy groups.
We use chain data as a compact calibration, not a
claim that general spaces or dependent types are abelian.

The connective path complex P(C) in positive degree k
has triples (x,y,h) in C_k x C_k x C_(k+1).
Its degree-zero group is the subgroup satisfying
x+y=d h. Differential is

    d_P(x,y,h) = (d x, d y, x+y+d h).

The constraint at degree zero is preserved by d_P,
since d^2=0, and d_P^2=0. Endpoint projection is a
chain map and is surjective in positive degrees;
under Dold--Kan this is a fibration of simplicial
abelian groups. The reflexive inclusion r(x)=(x,x,0)
is a chain map. The degree +1 map s(x,y,h)=(0,h,0)
satisfies d_P s+s d_P=id+r pr_1 (in characteristic two),
including degree zero by its constraint. Thus r is
a chain homotopy equivalence, and this is a genuine
path-object factorization of the diagonal in the
connective chain model (and hence a calibration of
the inner identity object). There is no transport
of arbitrary dependent motives in this code.

Take O at observation dimension m to be the finite
product of this complex over the vertices of m, with
cube restriction by precomposition on vertices. Use
R(X)=X x X, which is a right adjoint to the binary
coproduct functor, not the full marked R of section 1.
The final tree has one local complex at each finite
binary word. Forming the path object pointwise commutes
strictly with the product in this chain presentation
and with the observation restriction and child shifts.
The code tests a finite depth-four prefix only; the
formula for the unbounded tree is pointwise, not a
finite-state equivalence test for arbitrary trees.

Local execution:
    5632 differential-square checks; 6208 contraction checks
    13 tested nontrivial homology degrees (uniform formula)
    48 path restrictions; 96 child/restriction checks
    depth-four non-boundary mutation rejected

The checks enumerate all valid triple coefficients at
degrees 0..12, and all maps from observation dimension
0..3 to dimension 2 on a depth-four tree prefix.
The negative test changes an endpoint by c at one deep
node/vertex: the degree-zero path equation has no
solution there, regardless of other path coordinates.
The nonzero homology in ALL degrees and path-object
laws follow algebraically, not from the finite tests.
This is not a general equality algorithm or HoTT
type checker.

## 5. Next research decision

We have separated two mechanisms that must not be
confused: marked requests govern observation, while
inner identity must already carry homotopy. A viable
independent calculus needs a local language with
uniform higher identity, not simply more guarded
requests. Investigate a concrete syntactic candidate
for local inner path introduction and dependent
elimination, with explicit normal forms and
univalence computation; compare against existing
globular and cubical/simplicial approaches without
assuming that any of them is the desired syntax.
The derived path signature can then test whether its
dependent action survives marked observation and
relative boundary assembly. In particular identify
where transport and the computational universe enter,
rather than postulate them from finality.

References for the semantic benchmark:
- M. Shulman, All (infinity,1)-toposes have strict
  univalent universes, https://arxiv.org/abs/1904.07004
- Dold--Kan correspondence,
  https://ncatlab.org/nlab/show/Dold-Kan+correspondence

The path-signature calculation and truncation barrier
are our derivations in the stated setting, not claims
of new general results in homotopy theory.

## Verification

Previous exact-head run 47664231062 at 14c5ae22 passed
191/191 expected Narya outcomes, 0/180 layout violations.
Apply the two exact Ruff layout hunks in higher_identity.py.
New experiment locally executed; exact blob verification
and combined-head CI required. No native declaration,
axiom, proof hole or test expectation changed.
