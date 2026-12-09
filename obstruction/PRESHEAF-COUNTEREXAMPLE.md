# A concrete presheaf obstruction for the ordinary forward interface

9 December 2026. Companion to [ordinary lifting proofs](ORDINARY-LIFTING.md). This develops the semantic motivation already recorded in the [technical note §4](TECHNICAL-NOTE.md), not a model of all higher-codata syntax.

Let C be the binary semicartesian BCH cube category. At dimension n, the vertices are V_n={0,1}^n, equivalently Hom_C(0,n). A substitution β:m→n induces V(β):V_m→V_n. Work in E=Set^(C^op), with extensional outer equality interpreted by diagonals, and parametric dimension shift P X(n)=X(n+1). This is the underlying presheaf and shift construction described in [Altenkirch, Chamoun, Kaposi and Shulman, Internal parametricity, without an interval](https://arxiv.org/abs/2307.06448) (see [technical reading](../literature/altenkirch-et-al-2024-technical.md)). That paper's model theorem concerns its specified POTT core; it does not automatically cover the extra indexed/higher codata of Narya.

## 1. Explicit object with terminal relative bridges

Define K(n)=Set(V_n,{0,1}), with restriction K(β)(f)=f∘V(β). This is a presheaf by composition of vertex maps. The two constant vertex functions give distinct global elements k0,k1:1→K: already K(0) distinguishes them.

For each n, the vertex set V_(n+1) is the disjoint union of two copies of V_n. Restriction along the two marked faces gives a natural bijection
```
P K(n) → K(n) × K(n).
```
Its inverse pastes the two functions on those disjoint vertex sets. Naturality in the parameter dimensions follows because (id+β) acts separately on each copy. Thus P K≅K×K over the two endpoints. For every generalized parameter and endpoint pair, the relative bridge fibre is terminal. Further relative bridge fibres of terminal objects are again terminal. These are actual natural maps with inverses, not a modal assumption or an identification of all outer points.

The collapse correspondence R:K×1→Type is constantly 1, represented by the identity span apex K×1 over K×1. The selected forward map is unique to 1, and the selected backward map chooses k0. The corresponding witnesses are unique. For every relative endpoint pair the two relative carrier fibres and the relative witness family are terminal, so at every successive relative depth the transport and lift data are the unique terminal maps. This gives explicit coherent data for the recursively iterated raw bisimulation interface in this interpretation: base fields as above, all descendants terminal. Permutations and parameter restrictions preserve these data. It does not give a term in nonmodal Narya or prove that its higher-codata formation is sound in E.

The strict label relation is outer diagonal equality on K. Its base forward/backward choices are identities with reflexivity witnesses. At related endpoints (equal outer labels), its relative relation is again diagonal equality on the relative bridge fibre: P preserves pullbacks and diagonals, and the endpoint restrictions reindex them. Repeat this observation to obtain identity/reflexivity choices at each relative depth. The terminal index relation likewise has unique choices. These provide the pointwise higher comparison data relevant to the constant-index, constant-transition instance of the upstream proposal, in the explicit semantic reading just described.

## 2. Construct the actual ordinary trees and comparison

For internal objects A,D, use T(A,D)=A^(List D) in E. Lists exist (coproduct of finite powers); exponential structure interprets generalized elements. Section 1.1 of [ordinary lifting proofs](ORDINARY-LIFTING.md) proves finality for this constant-branch polynomial and for its fixed-tree comparison family by finite-word observation. Crucially the tree object is not formed by taking pointwise function sets without accounting for substitution.

Take B=K,C=1,R constant 1. The exposing source x:T(K,K) is a global element, defined internally by x([])=k0, x(b::w)=b. If there were a forward lift at this x, the target tree y:T(K,1) would have a single one-step label g=y([*]). Comparison at the singleton word [(k0,*,*)] gives k0=g, and comparison at [(k1,*,*)] gives k1=g. Composing outer diagonal equalities gives k0=k1, impossible at dimension 0. This argument works for arbitrary target y and does not depend on its being the selected unfolding.

Consequently the ordinary forward-lifting morphism does not exist for these concrete constant-index polynomial coalgebras and their universal-pair comparison, despite the explicit higher data of Section 1. The same argument shows that no natural assignment of lifts to *all* instances of this interpreted interface exists. This is a nonmodal semantic counterexample to that explicit interface in E. It strengthens the motivation for the crisp modal test: no Sharp type former is needed to construct the semantic object.

## 3. Exact boundary of the result

This proof establishes the nonexistence of a morphism in a concrete presheaf setting with the stated tree and comparison objects. It is not a proof of syntactic nonderivability of IndexedForwardLifting in a formal nonmodal POTT extension. To obtain that claim one must interpret the actual higher-codata rules used by isBisim (including its higher action, dependent comatches, and recursive higher fields) and their conversion rules in a sound stratified model, and identify their semantics with the coherent data in Section 1. No such general interpretation is established here. The same restriction applies to transfer from the crisp modal refutation. POTT's extensional core model does not validate every intensional or higher rule by default.

All objects used in Sections 1–2 can be taken in a sufficiently large ordinary set universe, with the corresponding family/exponential constructions. There is no self-containing universe in the argument. We do not define a universe object closed under the full Narya syntax, or claim univalence in this extensional presheaf model. There is no argument against other notions of indexed M-type comparison, computational HOTT, or interval-free identity. This is a paper proof, not an independently mechanized model. No novelty claim.

## Signature-model follow-up

[isBisim semantics](ISBISIM-SEMANTICS.md) gives an explicit final-coalgebra model of the specified higher signature and identifies its terms with ordered matching choices. The codiscrete collapse span has these choices, hence an actual inhabitant of that semantic signature. Together with the ordinary M-type and diagonal-equality interpretations this refutes unrestricted lifting in the restricted model. It still does not establish nonderivability in all native nonmodal Narya, whose other rules are not modeled here.
