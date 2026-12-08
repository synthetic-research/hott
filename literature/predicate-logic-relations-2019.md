# Deriving Logical Relations from Interpretations of Predicate Logic

Claudio Hermida, Uday S. Reddy, Edmund P. Robinson, 2019. [Conference manuscript](https://www.coalg.org/calco-mfps-2019/files/2019/05/mfps19-hermida-reddy-robinson.pdf). Read 9 December 2026: selected §§2,5.1–3,6.1–2,7.1; Lemma 5.1, Prop.5.4, Prop.6.4, Examples 6.5–7, Thm.7.1. Screenshot failed; extracted text inspected.

Pred→Set forgets a predicate on a set. Rel_n→Set^n is obtained as its pullback along the n-fold product functor. Relations in this paper are ordinary subsets. Their exponential relates tuples of maps by the universal related-input condition.

For a fibration p:E→A and base adjunction f:B→A left adjoint to g, Lemma 5.1 constructs the right adjoint to the projection f*E→E by cartesian lifting of the counit at an object e, giving (g p(e), ε*e). The proof only needs these specific cartesian lifts. Proposition 5.4 factors an adjunction above a base adjunction into a change-of-base part and an adjunction over the identity, given the stated unit/counit lift conditions. In the product example the first part substitutes projections into the two predicates, and the vertical right adjoint takes their conjunction. For function spaces implication and quantification provide the vertical part. These are fibrational cartesian liftings, not the pointwise directional transport of our fibrancy interface.

Prop.6.4 transfers the adjunction through a commutative change-of-base cube under the stated cartesian lifting condition for the counit. Example 6.6 identifies a strictness problem for exponentials: the product of A_i×B_i is naturally isomorphic to, not literally equal to, the product of A_i times the product of B_i. The authors repair the square using an equivalent category retaining object labels, and adjust the product functor along the canonical isomorphism. This allows their strict change-of-base result to apply. No claim that all natural isomorphisms can be erased in dependent conversion.

Thm.7.1: a monad whose unit has cocartesian liftings along the forgetful functor admits an initial lifting. Lift the unit and use its composite cocartesian property to factor multiplication; the same property proves laws and initiality. The lifted functor need not be fibred. Remaining monad examples and full adjunction proofs not audited.

Scope: the exponential relation is a lifted type-former structure, not an assertion that every source map has a related target. Proof-relevant higher dependent witnesses are beyond this selected set-level treatment.
