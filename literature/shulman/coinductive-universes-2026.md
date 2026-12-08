# Coinductive Universes and Higher Observational Type Theory

Michael Shulman, joint work credited to Thorsten Altenkirch, Ambrus Kaposi and Szumi Xie. Chapman University, OCIE and MPP Seminar, 24 April 2026. [Slides](https://home.sandiego.edu/~shulman/papers/chapman-spring2026.pdf).

Coverage: selected slides 11–20, 24–29 and 31–42 (one-based PDF pages), inspected 8 December 2026; slide images checked for pp. 20 and 41. This is a research presentation, not an independent proof or verification of the later upstream code.

## Universe design (pp. 11–20)

An inductive interpretation of a universe uses type formers as constructors, with identity defined by recursion on codes; such constructor-sensitive identity can distinguish equivalent types, and adding a type former requires extending the closed collection of codes.

The coinductive intuition instead specifies a type by its elements and its family of identity types, which are again types. Products can use the product of component identities as their identity observation. For functions the naive pointwise clause needs generalisation, and ultimately the dependent function rule compares related inputs. The universe is intended to have equivalences as its identities. Crucially p. 20 qualifies the coinductive universe account as metatheoretic intuition, not an internal definition of the HOTT universe as codata. The subsequent POTT interpretation gives a partial mathematical account.

## From POTT to fibrancy (pp. 24–29, 31–38)

Reflexivity and congruence are treated together: the identity of a function compares its action on related arguments, including heterogeneous output comparisons for dependent functions. POTT interprets universe bridges as type-valued correspondences rather than requiring equivalences.

The aim is to restrict to pairs (A, phi), where phi : isFibrant(A). The higher coinductive predicate has right and left transport, corresponding lifts, and a recursive fibrancy observation on each relative bridge fibre. These operations provide substitution in families of fibrant types. The construction uses a higher coinductive account of the right adjoint to the bridge operation; the talk compares this with modal approaches to fibration classification.

## Reported theorem and limits (pp. 38–42)

The slides report a J eliminator for fibrant types with propositional beta, and identify universe identity with bisimulation for fibrant types. The speaker reports the two results as formalised in Narya. The bisimulation has inhabited partners on both sides and recursively compares the bridge types at related endpoints. This is not an assertion of outer uniqueness of all correspondence witnesses.

The talk describes universe fibrancy as unfinished and identifies computation for inductive types and the universe as exceptions to Narya's native implementation. Computational HOTT is described as conjectural. POTT normalization is implemented but its correctness is described as conjectural. The talk's model description and statements about type formers should be read with these explicit qualifications.

## Comparison with our research

The five fields correspond to the weak fibrancy signature in our [foundation module](../../fibrancy/foundations/fibrancy_transfer.ny). The conceptual coinductive universe is distinct from that predicate and from our conditional fixed-signature interpreter. The presentation does not establish that our ComparisonDiagonalLifts is necessary for native universe computation, nor does it resolve that obligation. It predates the November 2026 strong-fibrancy source inspected in our [retrospective](../../research/RETROSPECTIVE.md); the two accounts must not be conflated.

Next reading: reconstruct the rules of the 2022 talks and compare them to the 2024 POTT paper, this presentation, and the current upstream source. In particular trace the exact bisimulation/equivalence formulations, the J computation rule, the higher-codata formation rules, and the dependencies of universe transport.
