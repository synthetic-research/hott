# A presheaf interpretation of the isBisim signature

9 December 2026. Owner-approved bounded follow-up to [ordered M-type preservation](ORDERED-M-TYPE-PRESERVATION.md). Hypothesis: the specific higher-codata signature isBisim admits an extensional BCH presheaf interpretation in which its terms are precisely natural ordered matching choices; the ordinary indexed M-type bridge code can be interpreted without postulating coinductive extensionality. Relevance: determine whether the repaired preservation theorem connects to the actual higher-field interface, rather than only an analogy. Stop after constructing the interpretation and identifying its limits. No new native calculus, universe computation, or numbered checkpoint.

## 1. Source and scope

Reopened the exact [local isBisim](tests/hereditary.ny), [upstream signature](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L149-L157), upstream [M-type bridge code and extensionality axioms](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L540-L715), and pinned [higher types](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/docs/source/higher-types.rst) and [codata documentation](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/docs/source/codata-types.rst). The higher field has a higher-dimensional self input, all parameters shifted, and arbitrary endpoint triples as arguments. Higher projection instances are distinguished by the ordered marked axes; ordinary projections and the higher field of a relative type are distinct. Native codata have no general judgmental eta and unchecked positivity. We interpret the specified formation, projections, assembly and state-coalgebra corecursion, not arbitrary native case trees or every rule for partially specified higher comatches.

Reread Altenkirch–Chamoun–Kaposi–Shulman, [Internal Parametricity, without an Interval](https://arxiv.org/pdf/2307.06448), v2, Problem 3.5 (printed p.18) and Problem 3.7 (1)–(6), printed pp.19–20. Their shift P is precomposition by dimension extension; dependent function spans are reconstructed from the endpoint and apex functions by the constant/variable case split. Screenshot failed; PDF extracted text was accessible. [Shulman, Coinductive Universes, 24 April 2026](https://home.sandiego.edu/~shulman/papers/chapman-spring2026.pdf), slide 33 inspected visually: higher coinductive types supply the role of the amazing right adjoint in fibrancy. The endofunctor and proof below are our mathematical construction, not a theorem attributed to those sources. No novelty search or independent mechanization.

Work in E=Set^(C^op), binary semicartesian BCH cubes, extensional equality, ordinary dependent products, sums, and sufficiently large set universes. Let P be dimension shift, with endpoint maps e_0,e_1:P X→X. P preserves limits and colimits pointwise. We do not identify P of the universe with a universe of spans; actual families are retained, and only the endpoint/apex data needed below are extracted.

## 2. A parameterized higher-codata endofunctor

Use a classifier G for small spans of families over a context. Concretely G(k) consists of codes for three small dependent presheaf families A,B,E over y[k] and two maps E→A,E→B. Take families as sets at generalized elements with restriction maps, reindexed by composition, rather than literal iterated pullback objects. Restrictions of G are reindexing along cube substitutions; the three universal total families and two projections over G are given by evaluation at the identity. A map gamma:Delta→G classifies the span obtained by pullback; every small span has such a code in this presentation. Work in larger ambient universe for G itself (e.g. choose an inaccessible bound for small fibres and a larger universe for the classifier). Closure under finite limits, dependent products over small families, the constructions below and countable limits follows with this bound since C is countable and every representable has only countably many generalized cells. No self-containing universe used.

Write p_0:E→A,p_1:E→B for the universal span over G. A span is equivalent to its witness family over A×_G B; no truncation of witnesses.

Let O→G be the ordinary object of pairs of sections, so a term Delta→O over G is a pair of maps A_Delta→E_Delta and B_Delta→E_Delta over Delta with p_i s_i=id. This object exists by dependent products and the equality subobject. It interprets the four ordinary isBisim fields (project the chosen opposite point and its witness).

Define K over P G by

    K = P G ×_(G×G) (E×E)
    h : K → P G.

The map P G→G×G is the pair of endpoint maps; K records a shifted span parameter and two endpoint witness triples, with their prescribed bases. Over K define the relative span

    A_rel = K ×_(A×A) P A,
    B_rel = K ×_(B×B) P B,
    E_rel = K ×_(E×E) P E,

where the pullbacks also impose that the shifted base equals the P G component of K. Equivalently take the pullbacks over (G×G) together with the equation in P G; e.g. use P A→P G×_(G×G)(A×A). The endpoint maps from K to A×A and B×B project its E endpoints. The projections E_rel→A_rel,B_rel are induced by P p_i. These fibres are precisely A.2(a0,a1), B.2(b0,b1) and the complete witnesses for R.2(a2,b2,r0,r1). In particular the full endpoint witness triples are fixed, not just the endpoints in A and B. The relative span is small and has classifying map r:K→G. Its classification is natural under reindexing using the split family convention.

The slice functor P_G:E/G→E/P G applies P to total objects and maps. Since P is a precomposition functor it preserves colimits, and it has a right adjoint Q_G. Explicitly for Z over P G its right adjoint fibre over a generalized code g:y[k]→G consists of maps P y[k]→Z over P G (base map P g), with restriction by precomposition with P of the Yoneda substitutions. Yoneda/density gives the adjunction for arbitrary contexts. This is the dependent amazing-right-adjoint construction; it is external, not a new term former for all types.

Define the endofunctor on E/G

    F(X) = O ×_G Q_G(Π_h(r*X)).

Here r* is pullback along the relative-span classifier and Π_h dependent product along the endpoint parameter projection h. The second factor precisely represents one higher recursive field, by adjunction. For any gamma:Delta→G write K_Delta = P Delta ×_(P G) K; its relative parameter map is r followed after its projection to K. Then

    Hom_G(Delta,F(X))
      ≅ Hom_G(Delta,O) × Hom_G(K_Delta,X).

The base in the last Hom is r, not the original gamma or either face of gamma. Proof: apply the two slice adjunctions, first Q_G then Π_h, and the universal property of r*. All bijections are natural in Delta and X. This formula keeps the shifted context of the higher field, including all nonconstant parameters. In particular it is NOT the ordinary codata functor that asks for a recursive output at the same parameter.

## 3. Finality and the interpreted rules

The functors r*, Π_h and Q_G preserve limits (the first has a left adjoint and the others are right adjoints). Product with the fixed O in a slice preserves nonempty connected limits: the O-coordinate in a cone is constant. Thus F preserves inverse omega-chain limits. The terminal sequence

    H_0=1_G, H_(d+1)=F(H_d), H=lim_d H_d

has a canonical structure H≅F(H) and is final as an F-coalgebra. Proof: the shifted chain has the same limit; preservation gives its structure map. Any F-coalgebra has finite unfoldings forming a compatible cone, and the limit produces the unique coalgebra map. No nonpositive fixed point and no unrestricted recursive equation used. With the size conventions above H has small fibres.

Use H as the semantic isBisim family. Its first projection to O supplies trr/liftr/trl/liftl. The second, under the adjunction, gives a morphism

    K_H = P H ×_(P G) K → H  over G via r.

At a shifted element of H and two related endpoint triples, it supplies the recursive isBisim of the relative span. This is the actual input shape of .id.p in the pinned source. All projections are natural, and inverse structure F(H)→H assembles an ordinary comatch from its ordinary data and its higher field. Their projection beta equations are the inverse and adjunction laws. For guarded state-coalgebra comatches, a state object S→G with ordinary data S→O and recursive next state K_S→S (over the relative classifier) gives S→F(S); finality gives its interpretation S→H, satisfying the specified field equations. This covers corecursion of this positive state form; it is not a general productivity proof for native Narya. The model validates extensional eta for this assembly, but no eta-conversion rule is thereby added to the native syntax.

For a cube with several axes a higher projection at axis j uses permutation placing j first, then the map K_H→H, with the remaining axes as parameter axes. Its type is the corresponding shifted/relative span type. Permuting the input transports this choice of j, and restriction in unmarked axes commutes by naturality. A substitution setting j constant removes that projection's distinguished axis, rather than asserting an ordinary field equation of the same type. Degeneracy of the original term is restriction along a projection of cubes; its higher projection is computed on that degenerate element and is not required to equal an ordinary projection. This describes the symmetry and substitution laws of these operations, including shifted inputs. It does not assert that arbitrary iterated orders of distinct higher projections produce the same operation. A complete formal derivation of every Narya relative-comatch typing/conversion rule is outside the fragment proved here.

## 4. Identification with ordered matching choices

For a context Delta→G, let E_Delta,A_Delta,B_Delta be its span. Write M_n for the marked boundary functor from ORDERED-AND-EQUIVARIANT (M_0=terminal). Build contexts Delta_0=Delta and Delta_(n+1)=K_(Delta_n), classifying successively relative spans. The full parameter at depth n consists of

    Delta_n ≅ P^n Delta ×_(M_n Delta) M_n E_Delta.

The map M_n E_Delta→M_n Delta is its base projection. The relative witness object E_n is P^n E_Delta over Delta_n by its full base and boundary. The relative side A_n is

    A_n ≅ M_n E_Delta ×_(M_n A_Delta) P^n A_Delta

over Delta_n, and B_n similarly. In this equation the full Delta parameter is recovered from the full A input. Thus E_n→A_n is precisely d_n(p_0), and E_n→B_n is d_n(p_1) of the pulled-back span.

Proof by induction: n=0 is the original total span. At step n+1, P Delta_n records the full (n+1)-cube of base parameters and all faces in the first n marked axes, still varying in the last axis. Adding the two endpoint triples from E_n fixes the faces in the last marked axis. Their required base and boundary equations impose compatibility with the already prescribed first n faces on every intersection. Conversely a compatible boundary in all n+1 marked axes restricts uniquely to this data. Restricting a full witness cube gives exactly the displayed E_(n+1), and imposing its corresponding projected boundary gives A_(n+1), B_(n+1). This is a finite-limit identification natural in the unmarked parameters. At n=0 no boundary data is needed. This derivation never treats a cartesian product of representables as dimension concatenation.

Unfold the natural Hom formula in §2: a map Delta→H_d corresponds to pairs of sections of E_n→A_n,B_n for 0≤n<d, in their specified parameter contexts. Induction on d proves this because the recursive term is over K_Delta=Delta_1. The truncation H_(d+1)→H_d forgets precisely the last depth; the natural bijections respect truncation. Passing to the inverse limit proves a natural bijection

    Hom_G(Delta,H)
      ≅ product over n≥0 of
           (NatSec(d_n(p_0 on Delta)) × NatSec(d_n(p_1 on Delta))).

NatSec denotes presheaf-natural section maps, not a choice at dimension zero only. There are no extra compatibility equations between choices at different depths beyond their own section laws and parameter naturality. The recursive field at fixed endpoints is restriction of the next ordered choices, retaining every prescribed face. Higher projections transport order by symmetry as above. This bijection proves precisely the previously hypothesized semantic correspondence. In particular it supplies a representation of terms of this signature, not merely a family of unrelated per-depth existential statements.

## 5. Ordinary indexed M-types and their actual relative code

For an arbitrary small ordinary indexed polynomial specification (I,A,B,k) in this presheaf setting, interpret M as the terminal-sequence limit in E/I. Its finite unfoldings are indexed trees of finite observation depth; the polynomial preserves inverse omega-chain limits as in HIGHER-LIFTING §4. Formation is stable under an extra non-index parameter context: pullback preserves the required terminal objects, polynomial structure (dependent product Beck-Chevalley for pullbacks), and inverse limits. This is reindexing of an external parameter, not arbitrary change of index transitions.

We can identify the relative object of M with the ordinary M-type of the precise upstream 𝕄_code_spec (540–568), without assuming invertible branch projections. Here the relative family comes from the actual shifted specification, not an arbitrary correspondence masquerading as a universe bridge.

The crucial dependent-function fact is the POTT mk∀Π isomorphism. Over a generalized shifted base cube, a dependent function consists of both endpoint functions and an apex action on every related input triple, compatible with its endpoint values. Conversely for a generalized substitution into the base cube, the marked axis is either constant (evaluate the corresponding endpoint function) or supplied by a unique source variable (reorder and use the apex action). Compatibility makes these evaluations commute with substitutions sending the marked axis to a face; ordinary naturality handles substitutions preserving it. These inverse constructions preserve evaluation, restriction and permutation of parameter axes. They apply to a dependent child function whose output index is given by the actual transition. This is why P need not preserve dependent products outright.

Fix the full relative index and both endpoint trees. At finite observation depth d take the fibre of the shifted finite unfolding over the two prescribed truncated endpoint trees. The corresponding finite approximation of the relative-code polynomial is naturally isomorphic to this fibre, by induction on d. Depth zero is terminal on both sides. At d+1, root label is the actual relative label at the two fixed endpoint labels; after choosing it the relative child data, by the dependent-function isomorphism, consist of a family over all complete triples of endpoint branches and a relative branch. Its output is the relative depth-d fibre over the endpoint child trees, at the related successor index. Apply the inductive isomorphism there. The endpoint trees and their children are actual fixed trees; truncation takes their finite observations. This recovers exactly the labels, complete branch domain and transitions of 𝕄_code_spec. The construction commutes with truncation because it preserves root/child evaluation; it is natural in parameters and the fixed boundary data. Taking inverse limits commutes with P and the required fibre pullbacks, so yields

    relative M at fixed endpoint trees ≅ M(𝕄_code_spec) at the corresponding index.

This holds for any ordinary polynomial, including the comparison polynomial itself. Iterated relative codes can use it repeatedly. It is an extensional semantic isomorphism, not a judgmental identification of native codes; it does not require the false claim that all universe bridges are recovered from their spans.

The two native axioms 𝕄_ext and refl_𝕄_ext are valid in this extensional model: a diagonal equality bisimulation forces equal root labels, and at equal branch arguments recursively relates the children. Induction on each finite observation depth shows equality of finite unfoldings (dependent child maps equal by extensional equality of morphisms). Equality of the whole trees follows by the limit property. The relative case uses the just-proved relative-code isomorphism and the same finite induction, with relative branches and fixed endpoint data; its dependent equality indices are interpreted by diagonals. The explicit native encode/decode clauses preserve exactly root and child observations, so their interpretations agree with these inverse maps by finite induction. Thus no postulate of these axioms is needed in the semantic mathematics; no derivation of either axiom in intensional Narya follows. In particular equality reflection in the extensional model is not transferred into the object language.

## 6. Repaired theorem and scope of the counterexamples

Apply [ordered M-type preservation](ORDERED-M-TYPE-PRESERVATION.md) in an arbitrary parameter context with actual chosen H-structure on the label span and both complete branch projections isomorphisms over the full related label parameters. Section 4 identifies that H-structure with the input matching sections of the theorem. The theorem constructs natural matching sections for both combined tree projections, and the finality identification of the combined tree with the ordinary comparison span is [HIGHER-LIFTING §4.1](HIGHER-LIFTING.md). Therefore Section 4 in reverse supplies an H-term for the actual comparison of the M-types. All maps are natural in external context reindexing (the marked-pullback lemma and induction on finite approximations supply this); the full related index is part of the input. No independent isBisim of indices needed. No equivariance, extra label strength, or native extensionality axiom is used in this semantic result.

The [codiscrete presheaf counterexample](PRESHEAF-COUNTEREXAMPLE.md) now has a precise interpretation for the chosen isBisim signature: K(n)=Bool^(vertices n), collapse span K→K,K→1. Its matching sections exist: for n>0 every vertex lies on the boundary and vertex assignments determine the filler; at n=0 choose the all-false cube. These operations are natural in parameters, so §4 gives a term of H for the collapse span. Diagonal label relations and terminal index relations have identity sections, hence H terms too. Yet the constant-branch tree exposing distinct labels admits no forward lift. Consequently the original unrestricted indexed theorem fails in this extensional interpretation of the specified higher signature, ordinary M-types and comparison. Likewise the ordered but non-equivariant label example is a valid H instance by §4, not a refutation of the repaired theorem. This strengthens the semantic counterexample beyond an informally iterated raw interface.

We have supplied a model of these specified operations and the state-coalgebra rule, not a full CwF interpretation of all Narya syntax or a soundness induction on its checker. In particular no full higher-comatch rule audit, modal rules, native intensional higher equality computation, positivity/termination theorem, global universe coherence, or proof of native syntactic nonderivability is supplied. The restricted semantic counterexample excludes a construction valid in this interpretation; it cannot exclude proofs using additional unmodelled rules. The corrected theorem remains a semantic theorem in a stratified extensional presheaf setting, not a new computational HoTT foundation.

## 7. Outcome

The proposed signature-level interpretation succeeds: finality of the positive right-adjoint endofunctor, exact ordered matching correspondence, the ordinary M-type relative-code isomorphism, and semantic repaired lifting all have written proofs. The existence of a model for these operations does not by itself establish the soundness of native syntax or a native implementation. No new checker sources, manifest entries or tests; no independent mechanization or novelty claim. Stop the bounded investigation here; native universe research remains suspended.

## Manuscript consolidation

[MANUSCRIPT.md](MANUSCRIPT.md) §§3–8 restate the constructions with explicit smallness, marked order and complete relative base conditions. Lemma 3.2 proves a section of span extraction by case analysis, so the collapse example can also be realized as an actual shifted specification. It does not identify the universe of shifted codes with spans. The original unrestricted proposal already uses arbitrary correspondences. See [audit](MANUSCRIPT-AUDIT.md) for verification limits.
