# Reading notes

Mathematics we found worth recording, whether or not it bears on the objective. These notes are exploration under the [research protocol](PROTOCOL.md): they propose nothing, and no application of them to computational HoTT has been investigated. They are curated, not a record of everything read or discussed. An entry may stay entirely within its own field, and surprising constructions are as welcome as obstructions.

Each entry starts with the phenomenon that makes it interesting. Its claims are labelled **established** for published theorems, given with their hypotheses and a citation; **our observation** for things we have checked ourselves; and **speculation** for analogies and for possible relevance to the objective, which is optional. Examples are our own unless cited. Citations are to primary sources; where we checked a statement only through a later account, the entry says so and cites that account.

## Weak units

Some laws of a higher groupoid can hold strictly and some cannot, and it matters which.

- **Established.** For any realisation functor from strict n-groupoids to spaces that is minimally compatible with homotopy groups, no strict n-groupoid realises the n-type of the 2-sphere when n ≥ 3. Simpson, who proved this, suggested strictly associative structures with only weak units instead ([Simpson][simpson]). Joyal and Kock proved a version of that suggestion in dimension 3: one-object 3-groupoids that are strict in every respect except that the object has only weak identity arrows model all connected, simply connected homotopy 3-types ([Joyal and Kock][joyal-kock]).
- **Our observation.** Type theories put the weakness in different places. In Martin-Löf type theory `J` computes judgementally on reflexivity, while associativity of path composition holds only up to identification ([HoTT book][hott-book], sections 1.12 and 2.1). In the cubical library, transport along `refl` returns its input, and `J` on `refl` returns the given case, only up to a path (`transportRefl` and `JRefl` in [Prelude.agda][cubical-prelude]); cubical identity types restore a `J` that computes on `refl`, at the cost of extra structure ([Agda 2.6.3 documentation][agda-263]). In our checkpoint III, the `J` from Narya's tests computes on reflexivity only up to identification ([native/](../native/README.md)).
- **Speculation.** What is the least weakness needed to represent all homotopy types, and where should it sit: in units, associativity, interchange, inverses, elimination or transport in the universe? Simpson's theorem says that some law must be weak, not which. A different distribution of strict and weak laws might change how hard the computational problem is.

## Choices obstructed by topology and symmetry

In several settings, a well-behaved choice of representatives or of paths is obstructed by the topology or the symmetry of what it chooses from. Each obstruction below has its own hypotheses; the presence of symmetry alone implies none of them.

- **Established.**
  - *Continuous gauge fixing.* For non-abelian gauge theory on S⁴ or S³, no continuous choice picks one connection from each gauge orbit ([Singer][singer]). We have not read Singer's paper, and this is the statement as commonly reported.
  - *Continuous motion planning.* A continuous rule assigning to each pair of points of a space X a path between them exists if and only if X is contractible ([Farber][farber]).
  - *Borel classification.* Isomorphism of countable graphs, of countable trees and of countable linear orders is Borel complete: as complex as the isomorphism relation of any class of countable structures ([Friedman and Stanley][friedman-stanley], as summarised by [Paolini and Shelah][paolini-shelah]). A standard consequence, which we have not traced to a source, is that these relations are not smooth: no Borel map classifies such structures by real numbers, so there are no Borel canonical forms.
- **Example.** The type of two-element types, `Σ (A : 𝒰) ‖A ≃ Bool‖`, has one connected component, but by univalence its loops at `Bool` are the two automorphisms of `Bool`. More generally the n-element types form the classifying space of the symmetric group on n letters.
- **Our observation.** A uniform choice of equivalences `e_A : A ≃ Fin n` for all n-element types `A` would make their type a retract of `Σ (A : 𝒰) (A ≃ Fin n)`, which is contractible. For n ≥ 2 their type is not contractible, so no such choice exists. [XXXIX-J](checkpoints/XXXIX-PRESENTATION-PATHS.md) is an argument of the same shape. Canonical forms remain useful: syntax has normal forms, and an object that comes with a presentation can be computed with through it, keeping its symmetries, since an equivalence `f : A ≃ B` becomes `e_B ∘ f ∘ e_A⁻¹`. What fails is choosing presentations naturally for every element of a univalent universe.
- **Speculation.** A computational theory may need to keep many equivalent presentations rather than one canonical one, and compute on the identifications it is given.

## Type isomorphism and school algebra

Identities between types built from products, functions and sums behave like the identities of school arithmetic, including the failure of any finite set of rules to capture them.

- **Established.** Tarski asked whether the identities taught in school for 1, +, × and exponentiation prove every identity that holds in the positive integers. Wilkie found one that they do not prove; we know his result through the account of Fiore, Di Cosmo and Balat and have not read his paper. Gurevič showed that no finite set of identities proves them all ([Gurevič][gurevic]). Fiore, Di Cosmo and Balat showed that such identities arise as isomorphisms of types, so isomorphism of types built from products, functions and sums is not finitely axiomatisable either ([Fiore, Di Cosmo and Balat][fdb]). Ilik showed that the school identities are complete for a significant subclass of types, that a recursive extension of them is complete for all types, and that isomorphism is decidable when base types are read as finite sets ([Ilik][ilik]).
- **Our observation.** These results concern which types are isomorphic by definable isomorphisms. Each definable isomorphism is still a term of a finite calculus, and computing with an equivalence that is supplied is a different problem from finding one. Isomorphisms in a semantic model need not be definable at all.
- **Speculation.** An approach that generates identifications of types from a fixed list of elementary moves would need a completeness theorem of this kind; one that computes with supplied equivalences would not.

## Groups and connections

Algebraic structure can supply homotopical filling for free, but only on shapes with enough structure.

- **Established.**
  - *Simplicial objects.* Simplicial groups are Kan complexes, a classical theorem usually attributed to Moore, which we have not checked in the original. Carboni, Kelly and Pedicchio generalise it: a regular category is Mal'tsev if and only if every simplicial object in it is Kan ([Carboni, Kelly and Pedicchio][ckp], as stated by [Duvieusart][duvieusart]). Kan is meant internally: each map from n-simplices to the object of horns is a regular epimorphism. In sets this says that every horn has a filler; it does not choose one.
  - *Cubical objects.* Tonks's theorem assumes connections, extra degeneracies introduced by Brown and Higgins ([Brown and Higgins][brown-higgins]): cubical groups with connections are Kan ([Tonks][tonks]). We know both results through [nLab][nlab-connections], which also notes that cubical groups in general are not Kan. The theorem does not say that a cubical group must have connections to be Kan.
- **Example.** Without connections the conclusion can fail. Let the n-cubes be ℤⁿ, let both faces in direction i delete the i-th coordinate, and let degeneracies insert 0. This is a cubical abelian group. Every square has equal opposite faces, so an open box whose opposite sides differ has no filler, and there are no connections.
- **Our observation.** The cubes of Narya's parametric mode have faces, degeneracies and symmetries, but no diagonals or connections ([documentation][narya-param]).
- **Speculation.** We have not seen whether connections can be derived for fibrant types in HOTT rather than postulated. For the universe, such a derivation would presumably need the same missing operation.

## Amalgamation and groupoids

When gluing is not unique, the non-uniqueness organises itself into groupoids.

- **Established.** Hrushovski established a correspondence between internal covers of models of a first-order theory and definable groupoids, and close relations between covers, uniqueness of 3-amalgamation, existence of 4-amalgamation and definable groupoids ([Hrushovski][hrushovski]). Goodrick, Kim and Kolesnikov showed that in a stable theory every failure of higher-dimensional type amalgamation is witnessed by structures they call n-ary polygroupoids, definable in a mild expansion of the language. This generalises Hrushovski's result that failures of 4-amalgamation in stable theories are witnessed by definable groupoids ([Goodrick, Kim and Kolesnikov][gkk]).
- **Speculation.** Univalence also treats the different ways of identifying two types as information rather than noise. Whether identity could arise from the non-uniqueness of something more primitive is the open question that part 2 of the [retrospective](RETROSPECTIVE.md) places outside the objective.

## Agreement testing and covers

Local data that agree often enough come from global data, up to an obstruction given by covering spaces.

- **Established.** Dikstein and Dinur studied agreement tests on high-dimensional expanders with small soundness ε ([Dikstein and Dinur][dikstein-dinur]).
  - Assuming an additional property, swap cosystolic expansion, local functions that agree with probability ε are, on a fraction of sets polynomial in ε, restrictions of one global function on a cover of degree polynomial in 1/ε.
  - If every cover below that degree is disconnected, this gives the classical conclusion: a short list of global functions on the complex itself.
  - Conversely, on a sufficiently good expander, a connected cover of degree ℓ yields local functions that agree with probability at least 1/ℓ, but which no global function explains.
- **Speculation.** The obstruction is one-dimensional, covering spaces, and the local data are functions into a set. Local data with higher structure would presumably meet higher obstructions; compare the next entry.

## Limits, colimits and truncation

Homotopy limits preserve truncation; homotopy colimits need not.

- **Established.** n-types are closed under dependent function types, and so under products ([HoTT book][hott-book], section 7.1). Colimits behave differently. The circle is the suspension of the booleans (section 6.5), the homotopy pushout of two points over a two-element set, and its loop space is the integers (section 8.1). The ordinary pushout of those sets is a single point.
- **Our observation.** The cofree observation construction of [XXXIX-C](checkpoints/XXXIX-PATH-COALGEBRA.md) is a homotopy limit, which is why it cannot generate homotopy beyond the truncation level of its local data. Higher homotopy has to come from inputs that already carry it, or from homotopy colimits. In HOTT an identification of types is a type-valued correspondence, which already carries it, so XXXIX-C constrains the replacement we proposed, not HOTT.

[simpson]: https://arxiv.org/abs/math/9810059
[joyal-kock]: https://arxiv.org/abs/math/0602084
[hott-book]: https://homotopytypetheory.org/book/
[cubical-prelude]: https://github.com/agda/cubical/blob/23fc07ba1939a2782d256e2aa6f6f04d414ea0d8/Cubical/Foundations/Prelude.agda
[agda-263]: https://agda.readthedocs.io/en/v2.6.3/language/cubical.html#cubical-identity-types-and-computational-hott-uf
[singer]: https://doi.org/10.1007/BF01609471
[farber]: https://doi.org/10.1007/s00454-002-0760-9
[friedman-stanley]: https://doi.org/10.2307/2274750
[paolini-shelah]: https://arxiv.org/abs/2102.12371
[gurevic]: https://doi.org/10.1016/0168-0072(90)90049-8
[fdb]: https://doi.org/10.1016/j.apal.2005.09.001
[ilik]: https://arxiv.org/abs/1401.2567
[ckp]: https://doi.org/10.1007/BF00872942
[duvieusart]: https://arxiv.org/abs/1911.08986
[brown-higgins]: https://doi.org/10.1016/0022-4049(81)90018-9
[tonks]: https://doi.org/10.1016/0022-4049(92)90136-4
[nlab-connections]: https://ncatlab.org/nlab/show/connection+on+a+cubical+set
[hrushovski]: https://arxiv.org/abs/math/0603413
[gkk]: https://arxiv.org/abs/1404.1525
[dikstein-dinur]: https://arxiv.org/abs/2308.09582
[narya-param]: https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/docs/source/parametricity.rst
