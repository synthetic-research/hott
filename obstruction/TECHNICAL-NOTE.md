# A branch-collision obstruction to componentwise higher bisimulation of M-types

Research note — 5 December 2026. Preliminary; not a publication or a claim of novelty.

## Abstract

We examine a proposed componentwise higher-bisimulation principle for indexed M-types in Michael Shulman's experimental fibrancy development for Higher Observational Type Theory (HOTT). Universal comparison of continuations along related branch pairs can force outer equality of distinct observationally related points. We prove that the proposed forward-lifting principle implies outer uniqueness of both endpoint partners of every raw higher bisimulation, and hence that its two transport maps are outer quasi-inverses. For constant branching and strict node-label comparison, outer uniqueness of source partners is also sufficient for forward lifting, provided a backward selection with witnesses is supplied. We reproduce the indexed signature with one added hypothesis (§1), check these implications using Narya, and refute the crisp form of the forward principle in Narya's discrete-spatial modal extension using a codiscrete two-point object. We do not establish a general nonmodal syntactic interpretation theorem, a model of the entire experimental compiler, or an obstruction to universe fibrancy itself.

## 1. Setting and source

Write `eq` for outer inductive equality, `Br` for observational bridges, and `isBisim` for the raw higher coinductive comparison of type-valued correspondences in `bisim.ny` (not the fibrant-valued version in `homotopy.ny`). The raw predicate includes transport maps in each direction, their chosen correspondence witnesses, and recursive comparison of relative bridge types along arbitrary related endpoints and witnesses. It is not the usual bisimulation predicate for two coalgebras of one fixed endofunctor.

The source under investigation is [Shulman, `fibrancy/bisim.ny`, revision df1f925](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny). In particular:

- Lines 149–157: raw `isBisim`.
- Lines 540–548: dependent M-type specification and type.
- Lines 716–762: specification correspondence, correspondence M-type and componentwise bisimulation hypotheses.
- Lines 824–836: proposed `𝕄_bisim` definition, with unfinished fields.

We transcribe the definitions and signature with local aliases for sum and product types, without importing the unfinished body. One deviation: our `𝕄_spec_isBisim` keeps the index-bisimulation field `b2 .R`, which the source comments out as unused (lines 755–756). This only adds a hypothesis to `IndexedBisimulationPrinciple`, so the source's signature implies ours. Every consequence of `IndexedBisimulationPrinciple` or `IndexedForwardLifting` below, including the refutations, therefore also applies to the source's exact signature. The source presents an attempted construction, not an established theorem. `IndexedBisimulationPrinciple` in `tests/indexed.ny` names its type. `IndexedForwardLifting` names the weaker type obtained by requiring just a target and a comparison witness for every source, for all specifications satisfying the same hypotheses. The checked `forward_lifting_from_bisimulation` maps `IndexedBisimulationPrinciple` to `IndexedForwardLifting`.

## 2. The non-indexed problem

Let B and C be branch types, R : B → C → Type a correspondence, and suppose we are given a selection s : C → B and witnesses λ(c) : R(s(c),c). Define Tree(A,D) by the destructors recv : A and send : D → Tree(A,D). We use source Tree(B,B) and target Tree(B,C).

A coinductive witness Compare_R(x,y) has fields

    label : eq B (recv y) (recv x)
    child : (b : B)(c : C) → R b c → Compare_R(send x b, send y c).

Consider the two statements

    Lift(R) = Π x : Tree(B,B). Σ y : Tree(B,C). Compare_R(x,y)
    Unique(R) = Π b b' : B. Π c : C. R b c → R b' c → eq B b b'.

**Proposition 1 (exact criterion).** Under the selected-witness assumption, Lift(R) and Unique(R) imply one another. This means maps both ways, not an equivalence of the witness types.

*Necessity.* Given b,b',c and witnesses r,r', take a source tree x whose child at any branch d has label d (and constant descendants). Its root can be labelled b, so the proof does not need a global inhabitance assumption on B. If (y,w) = lift(x), put g(c) = recv(send y c). The two child observations of w give eq B (g(c)) b and eq B (g(c)) b'. Inversion and composition yield eq B b b'. The argument observes just one child and never requires equality of coinductive objects.

*Sufficiency.* Define T(x).recv = x.recv and T(x).send(c) = T(x.send(s(c))). Construct L(x) : Compare_R(x,T(x)) corecursively. Its label is reflexivity. Given b,c,r, apply uniqueness to λ(c),r to obtain p : eq B (s(c)) b. The recursive witness L(x.send(s(c))) has source x.send(s(c)) and target T(x).send(c). Transport this witness in its source index along p using outer identity elimination. No inner fibrancy of Compare_R is needed. The result is L(x).child(b,c,r).

The checked declarations are `necessary`, `reindex_tree`, `cast_source`, `reindex_lift` and `sufficient_selected` in `tests/selected_branch_criterion.ny`. The recursive witnesses are constructed under the child observation with a nonrecursive outer equality eliminator. Narya does not check their productivity. An independent productivity justification would require a suitable guarded-corecursive semantics (the eliminator must not demand further observations of the recursive witness before returning the next observation). We claim compiler acceptance, not a checked productivity theorem.

This proposition imposes no uniqueness of correspondence witnesses. For general indexed transitions that depend on r itself, endpoint uniqueness does not suffice by this proof: equality of the total pairs (b,r) may be required. Outer contractibility of each total branch fibre is a candidate stronger sufficient condition for the local lifting step, not a proved full higher comparison theorem.

## 3. Implications for the actual indexed proposal

Specialise the source specification to terminal index types, a terminal index correspondence, constant index transitions, strict outer-equality comparison of common labels B, and arbitrary branch correspondence R carrying raw higher bisimulation β. `diagonal_bisim` supplies the label bisimulation; `ibisim` supplies the index bisimulation required by the added `b2 .R` field. Inspecting the exact `corr_𝕄_spec` child witness at ((b,c),r) gives the equality in the necessity proof of Proposition 1. Thus `forward_collision` checks:

    IndexedForwardLifting → Π B C R. isBisim B C R → Unique(R).

The reversal of a raw higher bisimulation swaps transport and lifting fields, and recursively swaps the relative bridge comparison. The checked `reverse_bisim` applies even to proof-relevant correspondences. Applying `forward_collision` to the reversed comparison yields the dual endpoint-uniqueness theorem `unique_right_partner`.

**Proposition 2 (collapse from forward lifting alone).** If IndexedForwardLifting is inhabited, the transport maps f : B → C and g : C → B of every raw higher bisimulation are mutually inverse up to outer equality.

*Proof.* Given b, the chosen witnesses R(b,f(b)) and R(g(f(b)),f(b)) imply eq B (g(f(b))) b by source uniqueness. The dual argument applied to R(g(c),c) and R(g(c),f(g(c))) gives eq C (f(g(c))) c. This is `forward_inverse`. Standard adjointification can strengthen quasi-inverse data to coherent equivalence data; we do not include that additional step in this file. The support of R thus coincides logically with the graph of f, using the chosen lifting and outer identity elimination in the reverse implication. Neither proof gives outer uniqueness of witnesses of R, or an equivalence between R(b,c) and an outer equality type.

A related collapse is `contr_from_hereditary_forward`: under IndexedForwardLifting, hereditary inhabitance Hereditary(A) implies outer contractibility of A. The raw bisimulation to Unit uses `all_bisim` from checkpoint IV; all relative bridge fibres of A carry chosen inhabitants recursively, and the correspondence is constantly Unit.

## 4. Modal counterexample and nonmodal scope

Take K = Sharp(Bool) in the discrete-spatial modal extension. Let k0 and k1 contain different Boolean constructors. Every observational bridge fibre of K is an empty record (Unit-like), so it is outer-contractible and supports the hereditary-inhabitance predicate. The correspondence R(k,*) = Unit between K and Unit has a complete higher bisimulation (`counter_bisim`). The strict diagonal label correspondence has the separately constructed `label_bisim`. There is a checked separation theorem for crisp outer equality, `separate_crisp : (p :♭| eq K k0 k1) → Empty`. No arbitrary unmodal projection of the underlying Boolean is used.

**Proposition 3 (crisp refutation).** The compiler accepts both `no_crisp_indexed : (claim :♭| IndexedBisimulationPrinciple) → Empty` and `no_crisp_forward : (claim :♭| IndexedForwardLifting) → Empty`. Apply `forward_collision` to the two points, whose R-witnesses are trivial, and then the crisp separation theorem.

The counterexample uses modal type formation, so the proposition is not a term of type IndexedForwardLifting → Empty in nonmodal POTT. To rule out a closed nonmodal proof by this route, one must justify the forward interpretation of the relevant nonmodal derivations in a sound modal extension; reverse conservativity is not required. Such an embedding is not proved here. Narya's unrestricted self-containing universe and unchecked recursion also prevent reading compiler acceptance as a consistency theorem.

There is independent semantic motivation in semicartesian cubical presheaves: take the right adjoint of vertex evaluation on a two-element set S. Its n-cubes are maps {0,1}^n → S. Prescribing opposite faces uniquely determines a cube, naturally in the other dimensions. Thus its relative bridge fibres are terminal, while the outer diagonal equality separates its two global vertices. This describes the intended counterexample in a stratified presheaf fragment. We do not assert a model of the whole higher-coinductive source calculus without a separate soundness construction.

## 5. Prior work and possible novelty

The universal quantification over related input pairs in Compare is the familiar function-space clause of a logical relation. It does not in general preserve totality under a change of domain relation. The identity observation B → B in Proposition 1 exposes exactly that elementary obstruction. We make no novelty claim for this relational fact, inverse-law argument, or the standard corecursive reindexing construction.

The potentially useful contribution is the application to the exact higher-observational indexed M-type proposal, including a complete higher-bisimulation witness and a checked crisp refutation, rather than a counterexample using merely total ordinary relations. No independent publication or priority claim is made; the search so far is preliminary. The inspected source itself marks its M-type comparison unfinished. Whether the author already knows the obstruction is unknown.

References (scope: background and precise source identification, not a comprehensive literature review):

1. Michael Shulman, [Fibrancy in HOTT](https://github.com/gwaithimirdain/fibrancy/tree/df1f9252820a218fca2dc90ac1dfc955e24c6689), especially `bisim.ny`. Experimental source.
2. C. Hermida, U. S. Reddy, E. P. Robinson, *Logical Relations and Parametricity — A Reynolds Programme for Category Theory and Programming Languages*, ENTCS 303 (2014), 149–180. [DOI](https://doi.org/10.1016/j.entcs.2014.02.008). Background for function-space logical relations.
3. T. Altenkirch, Y. Chamoun, A. Kaposi, M. Shulman, *Internal Parametricity, without an Interval*, POPL 2024. [DOI](https://doi.org/10.1145/3632920), [arXiv](https://arxiv.org/abs/2307.06448). Background for semicartesian cubical-presheaf semantics; its model theorem is not automatically a soundness theorem for all Narya extensions.
4. Narya documentation, [Parametricity](https://narya.readthedocs.io/en/latest/parametricity.html), [HOTT](https://narya.readthedocs.io/en/latest/hott.html). Distinguish the current implementation from the intended theory.

## 6. Reproduction and limits

From the repository root, run `python3 verify.py replay /path/to/narya --suite obstruction` (or `python3 obstruction/run.py /path/to/narya`) with the pinned static executable for revision 900e3a04, built by [CI run 47229636239](https://github.com/gwaithimirdain/narya/actions/runs/47229636239); the root README says where to obtain it now. The runner checks its SHA-256 and writes full diagnostics to `verification_replay.json` at the repository root. At this checkpoint all seven invocations matched expectations: six accepted files, one intended conversion rejection. `selected_branch_criterion.ny` (then `repair.ny`) was added at checkpoint VI; previous files are reused from checkpoint V. The initial direct dependent match of h(b,c,r) failed conversion, then an explicit source-index cast using a separate equality eliminator resolved it. No axiom or hole was inserted. This is an actual run, not a simulation. `results.json` is the archived report of that run; a replay does not change it.

The proof files are not proofs in a universe-stratified, independently productivity-checked calculus. The note's negative result concerns a particular proposed universal-pair comparison, not all possible higher coinductive comparisons or HOTT universe fibrancy. The next useful review should concern the sound interpretation of the relevant fragment and the local hypotheses in the specific fibrancy construction. No repository changes or Agda execution are part of this checkpoint.

## 7. Independent ordinary proof follow-up (9 December 2026)

[ORDINARY-LIFTING.md](ORDINARY-LIFTING.md) gives a stronger exact factorization criterion for inhabited common labels with no selection premise, and recovers Proposition 1 constructively using finite-word induction rather than unchecked corecursion. It supplies a sufficient ordinary dependent indexed forward-lifting theorem with contractions of complete branch-witness fibres and explicit indexed final coalgebra assumptions. [PRESHEAF-COUNTEREXAMPLE.md](PRESHEAF-COUNTEREXAMPLE.md) expands the codiscrete semantic motivation into an explicit presheaf counterexample to the ordinary forward interface with coherent iterated relative data. It is not a soundness or syntactic nonderivability theorem for the full nonmodal higher-codata extension. These are new written proof developments, not newly checked declarations or novelty claims. The historical test evidence above is unchanged.
