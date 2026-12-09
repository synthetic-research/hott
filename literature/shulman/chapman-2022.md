# Higher Observational Type Theory: an autonomous foundation for univalent mathematics

Michael Shulman, joint work with Thorsten Altenkirch and Ambrus Kaposi, Chapman University, 23 September 2022. [Slides](https://home.sandiego.edu/~shulman/papers/chapman-fall2022.pdf). Coverage: PDF pp. 3–5, 13–19, 21–33, read 8 December 2026; p. 24 screenshot checked. Page numbers are one-based. Expository account, not a complete formal specification.

## Mathematical content

For a type-valued correspondence R:A→B→U, bitotality is the pair of dependent functions returning a partner and a witness in each direction (p. 24). Every universe identification supplies such data; the reflexive identification supplies the intrinsic identity family (p. 25). Applying reflexivity of a family B:A→U to an identification p gives a correspondence between B's endpoint types. Its directional partner operation yields substitution. The relation itself gives the dependent identity used in the observational rules for Σ and Π.

The family (X,x,y)↦Id_X(x,y), with domain Σ(X:U)(X×X), is itself subject to congruence. Thus a universe identification and two related endpoint pairs induce a universe identification of the two identity types (p. 30). This explains why the data of a universe identification are not exhausted by the bitotal relation. In particular, transporting reflexivity supplies identity between two elements sharing a related partner. The reverse direction uses the graph of an equivalence, with further structure left implicit in the slides.

## Scope

The talk's bitotality is not ordinary contractible-fibre equivalence, and no such equivalence for arbitrary raw POTT relations follows. The exposition relies on congruence in the intended HOTT. Compare the spring 2022 one-to-one correspondence account and the explicitly recursive bisimulation in [ASL 2025](asl-2025.md). This shows a historical connection, not a proven equivalence of signatures.

The author motivates the system by representation invariance and autonomy from set theory and homotopy theory. The slides omit technical details, and do not establish normalization, decidability or universe computation.
