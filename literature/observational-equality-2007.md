# Observational Equality, Now!

Thorsten Altenkirch, Conor McBride, Wouter Swierstra, PLPV 2007, pp.57–68, [DOI](https://doi.org/10.1145/1292597.1292608). Reading 9 December 2026: selected §§3–6, Lemmas 1,3,6 and Theorem 4/Corollary 5, using the [author's PDF](https://people.cs.nott.ac.uk/psztxa/publ/obseqnow.pdf) and extracted text (screenshot unavailable). Not a proof audit or implementation check.

## Heterogeneous equality and coercion

The core calculus distinguishes sets and propositions. Type equality Eq(S,T) and value equality eq(S,s,T,t) are proposition-valued. The clauses for matching canonical type constructors are structural; different canonical type constructors give falsity. For function equality quantify over both domain arguments and an equality of those arguments, then compare outputs heterogeneously. Pair equality compares first components and then second components at the respective instantiated types. W equality compares the root and every related pair of child inputs. Boolean equality distinguishes constructors. The rules for function type equality are contravariantly twisted in the domain, facilitating coercion.

The primitive coercion coe(S,T,Q,s) takes Q:Eq(S,T), s:S and returns T. Coherence coh relates s and its coerced value in heterogeneous equality. Function coercion casts the argument backwards and the result forwards; dependent output equality uses coherence. Coherence itself is propositional and does not need its own operational reduction for the original canonicity argument. The paper's restricted core is not an unrestricted universe-polymorphic theory.

## Computation and conversion

The normalization proof sketch simulates reductions in an intensional system supporting inductive-recursive definitions. Because contravariant recursion swaps the type arguments, the simulation computes both directions together. Lemma 1's sketch explicitly proposes a further encoding of inductive-recursion into indexed families HasCode(S) in a larger universe; §7 says this further encoding has not actually been implemented. The distinction matters when comparing with TTobs's mechanised proof. Consistency (Thm.4) instead uses the extensional model: Lemma 3 identifies observational equality with equality in that model, by induction on type codes; equality reflection is a feature of that model, not the source calculus. Canonicity follows by excluding closed stuck data, using consistency.

The first version of coercion can be stuck even when its two types are definitionally equal (e.g. a neutral type conditional). Section 6 refines conversion by type-directed quotation: eta-expand functions and pairs, identify boxed proofs and erase a neutral coercion when the quoted types coincide. Lemma 6 extends this to coercions at canonical binder types by induction, using disappearance of domain coercion before comparing the dependent range. Reflexive substitution is then definitionally the identity in the strengthened conversion. This is a type-directed equational refinement, not a reduction rule obtained by inspecting the equality proof. Distinguish the initial strong normalization sketch from proof obligations for the strengthened conversion.

The authors motivate this by recovering natural-number induction for a W-type encoding, where the beta rules initially contain coercions between definitionally equal types.

## Scope

Observational equality computes structurally and is proof-irrelevant. Neither arbitrary type equivalence as equality nor higher proof-relevant identity is established. The source's proof sketches and restricted calculus must not be attributed the full metatheory of later TTobs. See [TTobs 2022](ttobs-2022.md) and [HOTT 2022](towards-hott-2022.md). No formalisation checked here.
