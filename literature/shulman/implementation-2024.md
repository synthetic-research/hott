# Towards an Implementation of Higher Observational Type Theory

Michael Shulman, Running HoTT, Spring 2024. [Slides](https://home.sandiego.edu/~shulman/papers/running-hott.pdf).

Coverage: slides 18–26 (one-based PDF pages) inspected 8 December 2026; p. 25 image checked. Earlier slides and the actual implementation have not been systematically reconstructed in this record.

## Higher evaluation

Instead of reducing a separate congruence operator by traversing a function body after evaluation has already produced a closure, the proposal generalises substitution and evaluation to higher-dimensional environments. Each variable receives a cube of values. Faces act on environments, and evaluating in a face environment gives the corresponding face of the higher evaluation. Reflexivity of a function is evaluated using a degenerate environment; degeneracy also acts on values and closures.

For example, the action on a closure is obtained by applying the degeneracy to its stored environment, rather than evaluating under the lambda prematurely. The proposed substitutions are dimension-indexed and acted on by the BCH cube category, giving a cubical enrichment of the category of contexts. The talk suggests an enriched gluing proof for normalization and describes the resulting NbE algorithm and its use in checking equality.

## Scope and local relevance

The existence of an implemented algorithm and a suggested proof architecture does not establish its correctness or normalization of full HOTT. The presentation predates the current pinned compiler, so the precise correspondence must be traced in later documentation and source. This is directly relevant to our dimension-indexed boundary operations and [substitution-kernel exploration](../../research/checkpoints/XXXVIII-SUBSTITUTION-KERNEL.md), but it is not an equivalence between those constructions and the evaluator. In particular, the use of cubical structure in the metatheory does not amount to an interval sort in the object language.

Next reading: full slides, the POTT syntax equations in the POPL 2024 paper, and actual evaluator representation at a named revision. Record what is syntax, what is evaluation, what is a theorem, and what is an implementation invariant.
