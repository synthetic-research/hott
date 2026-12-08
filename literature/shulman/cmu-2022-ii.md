# Towards third generation HOTT II: Symmetries and semicartesian cubes

Michael Shulman, CMU HoTT Seminar, 5 May 2022. [Primary slides](https://home.sandiego.edu/~shulman/papers/hott-cmu-day2.pdf). Studied pp. 4–10, 14–31, 35–41 on 8 December 2026 from extracted text; screenshot request failed. Not a complete reconstruction.

## Telescope formulation

An identity telescope Id_Δ(δ,δ') is defined recursively over telescope extension. At a new variable, its identity type depends on the identity substitution for the preceding variables. Congruence ap acts on a whole telescope. Unlike Part I, dependent Id is introduced separately in this presentation; the proposed equations relate it to ap on universe-valued terms.

## Why symmetry enters

The initial oriented transport and lifting operations only fill horns along one axis. Two degenerate squares also arise from a path p: refl_p and ap_(x↦refl_x)(p). The initial rules can leave the second stuck because reflexivity on a variable cannot reduce, while ap does not inspect p. Even the twice-degenerate case is not forced to coincide judgementally.

The proposed correction is a transpose sym on iterated identities: ap_(x↦refl_x)(p) ≡ sym(refl_p). Transposition also turns existing directional fillers into fillers along the other axis. The rules include involutivity, compatibility with iterated ap, and the adjacent-transposition braid law; iterated transpositions then provide symmetric group actions. This is permutation of independent dimensions, not reversal of a single path.

## Semantic ID structure

A category of contexts has an endofunctor ID with source and target to the identity functor and a reflexivity natural transformation splitting both. Natural adjacent symmetries satisfy symmetric-group relations. This gives a monoidal action of the opposite semicartesian cube category on contexts. Objects are finite sets; maps m→n are functions n→m+{−,+} injective on entries landing in m. Tensor is disjoint union. There are no diagonals or connections in this category.

For presheaf X with Day convolution, the cylinder by the representable 1 has n-cells X_n + X_n + Σ_(k∈n) X_(n−{k}), as obtained by the coend and Yoneda calculation (pp. 37–38). The two constant maps and n possible active coordinates give the summands. This formula does not carry over unchanged to cartesian cubes.

## Limits

This is an explanation of why geometry appears in the syntax from higher identity and computational constraints. It does not show that the choice of symmetry is forced in every possible foundational theory. Canonicity/normalization remained unproved for the proposed full theory (p. 29). The 2024 paper proves canonicity of a restricted internal-parametric fragment. See [evolution](hott-evolution.md).
