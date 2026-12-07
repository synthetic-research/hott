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
  - *Simplicial objects.* Simplicial groups are Kan complexes, a classical theorem usually attributed to Moore, which we have not checked in the original. Carboni, Kelly and Pedicchio generalise it: a regular category is Mal'tsev if and only if every simplicial object in it is Kan ([Carboni, Kelly and Pedicchio][ckp], as stated by [Duvieusart][duvieusart]). Kan is meant internally: each map from n-simplices to the object of horns is a regular epimorphism. In sets this says that every horn has a filler; it does not choose one. Fillers can still be chosen coherently in some cases: simplicial Mal'tsev algebras are *effective* Kan complexes ([van den Berg and Geerligs][van-den-berg-geerligs]), in the sense of [van den Berg and Faber][van-den-berg-faber], who equip a map with a structured collection of chosen lifts.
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

Homotopy limits preserve truncation at a fixed level; homotopy colimits need not.

- **Established.** n-types are closed under dependent function types, and so under products ([HoTT book][hott-book], section 7.1). Colimits behave differently. The circle is the suspension of the booleans (section 6.5), the homotopy pushout of two points over a two-element set, and its loop space is the integers (section 8.1). The ordinary pushout of those sets is a single point.
- **Our observation.** The level must be fixed: a limit of types whose truncation levels are unbounded need not be truncated. In spaces, the product of the Eilenberg–MacLane spaces K(ℤ, n) over all n ≥ 1 has homotopy group ℤ in every positive dimension, although each factor is truncated. The cofree observation construction of [XXXIX-C](checkpoints/XXXIX-PATH-COALGEBRA.md) is a homotopy limit, which is why it cannot generate homotopy beyond the truncation level of its local data. Higher homotopy has to come from inputs that already carry it, or from homotopy colimits, as in the next entry. In HOTT an identification of types is a type-valued correspondence, which already carries it, so XXXIX-C constrains the replacement we proposed, not HOTT.

## Quotients that remember identifications

Quotienting by a groupoid instead of an equivalence relation keeps the identifications as data, and iterated quotients of sets produce every truncated homotopy type.

- **Established.**
  - *The effective topos.* It is the exact completion of the category of partitioned assemblies ([Robinson and Rosolini][robinson-rosolini]). The construction factors in two steps: assemblies are the regular completion of partitioned assemblies, and the effective topos is the exact completion of assemblies ([Carboni][carboni]). We know both results through [Awodey and Emmenegger][awodey-emmenegger].
  - *Higher exact completion.* Stefanich develops exact completions of regular ∞-categories, in which the quotients are of groupoid objects rather than of equivalence relations ([Stefanich][stefanich]). The exact completion of an abelian category is the connective half of its bounded derived ∞-category, and its hypercompletion is the connective half of the unbounded one (Theorem 1.0.4). For sheaves of sets on a site, the exact completion consists of the truncated hypercomplete sheaves of spaces, and the hypercompletion of all hypercomplete sheaves of spaces (introduction). An exact (n,1)-category is recovered as the (n−1)-truncated objects of its exact completion (Proposition 2.3.7).
- **Example.** Regard a group G as a groupoid with one object. Its ordinary quotient is a point, but its homotopy quotient is the classifying space BG, whose loop space is G: the arrows survive as identifications.
- **Our observation.**
  - Assemblies are not exact. Give ℕ × Bool its standard realisers, and relate (n, b) to (n, c) for all n, b and c, but let a realiser of the relation between different booleans also carry whether the program with index n halts. This is an equivalence relation of assemblies: reflexivity and symmetry need no halting information, and in transitivity, if the two ends differ, one of the two given relations already carries it. The first projection to ℕ is its quotient, yet the relation is not the kernel pair of that map, because recovering its realisers from the kernel pair would decide the halting problem.
  - With the one-point site, Stefanich's result says that the exact completion of sets consists of the truncated spaces, and its hypercompletion of all spaces. Quotients alone never reach an untruncated type such as the 2-sphere. In XXXIX-C a limit could not raise the truncation level; here quotients reach every finite level, and only the hypercompletion reaches the rest.

## Changing the logic of a universe

A topos has subtoposes in which more propositions hold, and on the effective topos they are classified by kinds of oracle.

- **Established.**
  - *Topologies.* A Lawvere–Tierney topology on a topos is an operation j on truth values that preserves truth and conjunction and is idempotent. Its sheaves form a topos, reflective in the original one through a sheafification functor that preserves finite limits ([Mac Lane and Moerdijk][mac-lane-moerdijk], chapter V).
  - *The effective topos.* Its double-negation topology is the largest non-trivial one ([Hyland][hyland], as stated by [Lee and van Oosten][lee-van-oosten]), and its double-negation sheaves are the sets ([Hyland][hyland], as stated by [Kihara][kihara]). Writing `j_f` for the least topology that forces a function f from ℕ to ℕ to be total, `j_f ≤ j_g` exactly when f is Turing reducible to g ([Hyland][hyland], as stated by Lee and van Oosten, Theorem 3.4). A topology from Pitts's thesis forces every arithmetical subset of ℕ to be decidable, and its subtopos satisfies true arithmetic without being Boolean ([Lee and van Oosten][lee-van-oosten], Theorems 5.18 and 6.3).
  - *All the topologies.* Kihara describes every topology on the effective topos through reduction games with imperfect information. Bilayer functions are partial multifunctions whose input has a public and a secret part, and their degrees under bilayered Turing reducibility correspond to the topologies (Corollary 3.5, an isomorphism of poset reflections). As an application, no topology is minimal among those strictly above the identity ([Kihara][kihara]).
  - *Oracle modalities.* Swan formulates Turing reducibility in homotopy type theory through higher modalities, working in cubical type theory, with models in cubical assemblies and a formalisation in Cubical Agda ([Swan][swan-oracle]). An oracle is a map `χ : A → ∇₀B`, where ∇₀ reflects types onto the double-negation sheaves that are sets, and its modality is nullification at the types saying where the values χ(a) are defined. When B is double-negation separated, these types are propositions, and the modality is topological, hence left exact (Theorem 3.17). Section 9 gives non-topological modalities that can change homotopy groups of sufficiently high dimension; Example 9.8, for a non-computable oracle and assuming Church's thesis, shows that the separation hypothesis of Proposition 9.6 is needed.
- **Our observation.** On directed graphs, the presheaves on two parallel arrows, the double-negation closure of a subgraph adds every edge between its vertices, so the dense subgraphs are those that contain every vertex. A sheaf must therefore have exactly one edge from each vertex to each vertex, itself included, and the double-negation sheaves are equivalent to sets.
- **Speculation.** Swan's non-topological examples suggest that, for higher types, adding computational power and changing homotopy are not independent.

## Synthetic axioms and univalence

Several synthetic theories each add an axiom of the same form: a canonical map is an isomorphism. Univalence has that form too.

- **Established.**
  - *Differential geometry.* For a ring R and D = {d : R | d² = 0}, the Kock–Lawvere axiom says that the map `R × R → R^D` sending (a, b) to d ↦ a + bd is an isomorphism. The derivative of f : R → R at x is then the unique f′(x) with f(x + d) = f(x) + d·f′(x) for all d in D ([Kock][kock]).
  - *Algebraic geometry.* For a finitely presented R-algebra A, Spec A is the set of R-algebra homomorphisms from A to R, and synthetic quasi-coherence says that the map from A to the functions Spec A → R, sending a to φ ↦ φ(a), is an isomorphism of R-algebras (Axiom 2). The other two axioms say that R is a local ring and give Zariski-local choice, and the authors justify all three using a cubical model of homotopy type theory ([Cherubini, Coquand and Hutzler][sag]).
  - *Stone duality.* For a countably presented Boolean algebra B, Sp(B) is the set of Boolean morphisms from B to 2, and the first of four axioms says that the evaluation map from B to the maps Sp(B) → 2 is an isomorphism. The axioms prove Markov's principle, LLPO and the negation of WLPO, and every map from the unit interval to itself is continuous in the ε–δ sense ([Cherubini, Coquand, Geerligs and Moeneclaey][ssd]).
  - *Univalence.* The canonical map from identifications `A = B` to equivalences `A ≃ B` is an equivalence ([HoTT book][hott-book], section 2.10).
  - *Constructive models.* Bezem, Coquand and Huber modelled type theory in cubical sets, with a universe in which equivalences give equalities, in a constructive metalogic, as a step towards a computational interpretation of univalence ([Bezem, Coquand and Huber][bch]). Cubical type theory, in which univalence is provable, is based on a cubical-set model ([Cohen, Coquand, Huber and Mörtberg][cchm]). Coquand, Höfer and Sattler now build constructive higher sheaf models, including models of synthetic algebraic geometry and synthetic Stone duality ([Coquand, Höfer and Sattler][chs]).
- **Our observation.** Synthetic quasi-coherence implies the Kock–Lawvere axiom: D is Spec of R[t]/(t²), so the functions D → R are the elements a + bt of that algebra, each written uniquely. All four axioms say that a canonical comparison map is invertible, and each is postulated in the theory that uses it, so a closed term built with one need not compute. For univalence, computation came after a constructive model, and the model that justifies synthetic algebraic geometry is cubical too.
- **Speculation.** Whether the synthetic axioms can be given computational rules, as univalence was in cubical type theory, and whether that would again need an interval, we do not know.

## Realisability and univalence

Realisability builds a universe in which every function on the natural numbers is computable. Univalent universes have been built inside it using an interval; constructions without one are recent and partial.

- **Established.**
  - Church's thesis, that every function from ℕ to ℕ is computable, holds in the internal logic of Hyland's effective topos ([Hyland][hyland], as stated by [Swan and Uemura][swan-uemura]).
  - Uemura built a model of cubical type theory with a univalent and impredicative universe in cubical assemblies, the cubical objects in assemblies, and showed that this universe does not satisfy a form of propositional resizing ([Uemura][uemura]). Church's thesis fails in that interpretation of cubical type theory, although it holds in the internal logic, but it is consistent with univalent type theory: it holds in a reflective subuniverse ([Swan and Uemura][swan-uemura]). Swan and Uemura name cubical assemblies as one possible definition of an (∞,1)-effective topos.
  - Awodey and Emmenegger propose a candidate effective 2-topos built from coherent groupoids in presheaves on partitioned assemblies, whose fibrant objects are stacks. Its fibrant 0-types form a category equivalent to the effective topos (Corollary 20 of the arXiv version). Π-types and a univalent universe of 0-types are expected but not proved, the universe in work in progress with Anel and Barton ([Awodey and Emmenegger][awodey-emmenegger]).
  - Hofmann and Streicher's groupoid interpretation, which inspired homotopy type theory, had already considered "universe extensionality", a special case of univalence ([HoTT book][hott-book], introduction).
  - Maruyama's recent preprints, not yet refereed, claim the following.
    - A higher tripos-to-topos construction yields elementary ∞-toposes with bounded hierarchies of univalent universes. With strongly inaccessible size bounds, Kleene assemblies give a cumulative hierarchy of univalent universes whose 0-types form the effective topos ([Maruyama][maruyama-triposes]).
    - Realisability ∞-toposes of the form `Sh_j(Ex_∞ C)/B` are bounded: each object has a finite truncation level, depending on the object. In function realisability, as a map from Baire space into a univalent classifier `U_n` varies (n ≥ 2), the sets of inputs at which it admits a global path from the assigned code to the terminal code are exactly the `G_δ` subsets of Baire space. The effective topos is the category of 0-types of infinitely many pairwise inequivalent realisability ∞-toposes, slices distinguished by cohomology even when their bases have equivalent spaces of global points ([Maruyama][maruyama-realisability]).
- **Our observation.**
  - That different ∞-toposes share their 0-types is to be expected. Spaces with an action of the circle, the slice of spaces over BS¹ = K(ℤ, 2), form an ∞-topos whose 0-types are just sets, since a connected group acts trivially on a set. Yet it is not equivalent to spaces: every space is a colimit of copies of the point, but the circle acting freely on itself is not a colimit of copies of the terminal object. Maruyama's examples are slices of the same kind, over Eilenberg–MacLane objects; what is new is that the bases have equivalent spaces of global points.
  - In the groupoid constructions, identity in a quotient is given by data, the arrows of a groupoid, not by maps out of an interval. Above dimension one, a groupoid object in an ∞-category is a simplicial object satisfying conditions, so shapes return in the presentation.
- **Speculation.** Cubical type theory followed a constructive cubical model (previous entry). A constructive model of univalent universes in every dimension without an interval might be the corresponding starting point for a type theory without one. The groupoid constructions reach dimension one and Maruyama's claimed ones are bounded, so none yet covers an untruncated type such as the 2-sphere.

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
[van-den-berg-geerligs]: https://arxiv.org/abs/2402.10568
[van-den-berg-faber]: https://arxiv.org/abs/2009.12670
[brown-higgins]: https://doi.org/10.1016/0022-4049(81)90018-9
[tonks]: https://doi.org/10.1016/0022-4049(92)90136-4
[nlab-connections]: https://ncatlab.org/nlab/show/connection+on+a+cubical+set
[hrushovski]: https://arxiv.org/abs/math/0603413
[gkk]: https://arxiv.org/abs/1404.1525
[dikstein-dinur]: https://arxiv.org/abs/2308.09582
[narya-param]: https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/docs/source/parametricity.rst
[robinson-rosolini]: https://doi.org/10.2307/2274658
[carboni]: https://doi.org/10.1016/0022-4049(94)00103-P
[awodey-emmenegger]: https://arxiv.org/abs/2503.24279
[stefanich]: https://arxiv.org/abs/2310.12925
[mac-lane-moerdijk]: https://doi.org/10.1007/978-1-4612-0927-0
[hyland]: https://doi.org/10.1016/S0049-237X(09)70129-6
[lee-van-oosten]: https://arxiv.org/abs/1201.2571
[kihara]: https://arxiv.org/abs/2106.03061
[swan-oracle]: https://arxiv.org/abs/2406.05818
[kock]: https://doi.org/10.1017/CBO9780511550812
[sag]: https://arxiv.org/abs/2307.00073
[ssd]: https://arxiv.org/abs/2412.03203
[bch]: https://doi.org/10.4230/LIPIcs.TYPES.2013.107
[cchm]: https://arxiv.org/abs/1611.02108
[chs]: https://arxiv.org/abs/2605.15126
[swan-uemura]: https://arxiv.org/abs/1905.03014
[uemura]: https://arxiv.org/abs/1803.06649
[maruyama-triposes]: https://arxiv.org/abs/2610.27163
[maruyama-realisability]: https://arxiv.org/abs/2611.29832
