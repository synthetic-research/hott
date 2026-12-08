# Higher Observational Type Theory

Michael Shulman, joint work with Thorsten Altenkirch, Ambrus Kaposi and Elif Uskuplu, Texas State University, 21 April 2025. [Slides](https://home.sandiego.edu/~shulman/papers/txst-seminar.pdf). Coverage: pp. 1–7, 29–37, 42–47, 49–51, extracted text inspected 8 December 2026. Screenshot request for p. 44 failed.

## From type equality to inverse maps

The presentation treats universe identity E as a relation with directional transport and lift data. Congruence of the identity family produces an identification between identity types at two related pairs. Taking the related pairs (a,f(a)) and (g(f(a)),f(a)), transport of reflexivity back along that induced identification yields a path a=g(f(a)); the other inverse law is dual (p. 34). The argument takes place in the intended identity, not an outer equality on raw bridges. Conversely, the talk claims a graph relation of a type isomorphism extends to universe identity, including the congruence structure (p. 35); it does not give a full corecursive implementation here.

## Higher structure

The presentation sketches the universal property of a freely generated quotient without truncation and the circle as a special case. The encode/decode outline uses the successor equivalence on integers to define the family over the circle (pp. 42–44). This is a mathematical example of desired expressiveness, not evidence that the native circle eliminator computes or that the entire proof has been checked by Narya.

The supplementary slides make the transpose principle explicit: two differently oriented degenerate squares need a conversion rule, and a square needed for singleton contraction can be obtained by transposing a filler of the other orientation (pp. 49–51). This recovers the same motivation found in [CMU II](cmu-2022-ii.md). The inverse-map proof alone is not a witness-type equivalence; the presentation's univalence corollary requires the full intended theory.
