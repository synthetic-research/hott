# Retrospective of the computational HoTT investigation

6 December 2026. Part 4 records the owner's decision. This retrospective authorises no research.

This retrospective covers the investigation recorded in this repository and ends with a decision on whether and how to continue, as the [research protocol](PROTOCOL.md) requires. Earlier foundational investigations preceded this repository and are not covered. It starts by comparing our target with what the authors of higher observational type theory (HOTT) have built themselves, because that comparison decides whether the target is worth pursuing at all.

## 1. Our target and the HOTT authors' construction

Sources were read at Narya's pinned revision [900e3a04][narya] and at the latest commit of Michael Shulman's [fibrancy repository][fib], df1f925 of 25 November 2026. No commit between the pin and Narya's current master (2e08447, 5 December 2026) touches the files cited. Statements marked *checked* were run with the pinned Narya on 6 December 2026.

### 1.1 Native HOTT

- **What computes.** In Narya's HOTT mode, transport and lifting "compute only for" function types, zero-dimensional records and codata without higher fields, and glue types ([documentation][hott-doc]). Transport in the universe itself, and in codata with higher fields, is not implemented.
- **Where the rules come from.** The rules are bootstrapped from proofs written in Narya. [lib/hott/fibrancy.ny][bootstrap] proves that function types (`fib_pi`) and glue types (`fib_glue`, through `pre_univalence` and `isbisim_rtr`) satisfy the weak predicate `isFibrant`, whose fields are transports and lifts. The documentation says the parametric proofs "translate into the *definitions* of how the transport and lifting operations should compute on canonical types in the native HOTT mode". Outer equality appears in the bootstrap only as a device that "in practice … will turn out to always be rfl and thus reduce away".

### 1.2 HOTT inside parametricity

- **Type formers.** Narya's [fibrant_types.ny][ft] shows that weak fibrancy is preserved by most type formers. It uses three axioms for W- and M-types: `funext`, and extensionality of outer equality for M-types (`𝕄_ext`, `refl_𝕄_ext`). Indexed inductive types need fibrant replacement.
- **Univalence.** [univalence.ny][ua] turns bisimulations and one-to-one correspondences of fibrant types into bridges between them. [univalence_ee.ny][ua-ee] does the same for squares (`isBisim_ee`, `Gel_ee`, `univalence_ee`).
- **The universe.** The documentation says the universe "should be fibrant but this may not be provable internally".

### 1.3 The authors' work on the universe

The fibrancy repository holds two attempts.

- **Weak fibrancy, unfinished.** [univ.ny][univ] works on `Fib`, the universe of weakly fibrant types: composing and inverting bridges in `Fib`, and making the fibrancy predicate fibrant. It was last changed on 26 June 2026 and has more than 70 holes. Among them are the inverse of a bridge in `Fib` (line 384) and `fiblemma : isFibrant (isFibrant A)`, which has three versions (lines 392, 632 and 943), none complete. *Checked:* Narya rejects the file with type errors.
- **Strong fibrancy, complete under axioms.** [isstrongfibrant.ny][isf] defines `isStrongFibrant`: along a bridge, the partners of each point form a contractible type, with contractibility measured by outer equality, and the bridge types are again strongly fibrant. Strong fibrancy implies weak fibrancy (`issfib_to_isfib`). [sfib_universe.ny][sfu] proves `𝕤SFib : isStrongFibrant SFib`, so the universe of strongly fibrant types is strongly fibrant, and `SFib_univalence : Br SFib A B ≅ eq SFib A B`. That work is in commits 8bfcf83 to e2e6ec2, from 24 September to 4 November 2026. *Checked:* Narya accepts sfib_universe.ny and sfib_univalence.ny, each with its own flags.

  The proof assumes four axioms of the outer layer ([sfib_axioms.ny][sfa]):
  - `ua_contract`: univalence for outer equality;
  - `Gel_η`: every bridge in `Type` is the `Gel` of its pointwise types;
  - `sfib_prop`: any two witnesses of strong fibrancy are equal;
  - `funext`.

  Its corecursion takes crisp parameters under the discrete coreflector.

The repository's README describes its aim as "the construction of a model of Higher Observational Type Theory internally in Parametric Observational Type Theory", and says "a modified version of these proofs is used in the 'bootstrap' for Narya's built-in HOTT mode".

### 1.4 Where our target sits

Our target, `ComparisonDiagonalLifts`, is equivalent to `ComparisonBisimulation`: for every equivalence `e`, `FibrancyComparison A B e` is a higher bisimulation between `isFibrant A` and `isFibrant B`. It concerns weak fibrancy, the predicate the bootstrap uses.

- **The upstream work confirms the problem, not our route.** The authors' work on weak fibrancy is unfinished at a related point. `fiblemma` asks for the fibrancy predicate to be fibrant along bridges in `Fib`, and `ComparisonBisimulation` asks for a corresponding bisimulation along equivalences. That confirms the problem is real. It does not show that `ComparisonDiagonalLifts`, or any internal construction of weak fibrancy, is necessary for native HOTT. We have not shown that `fiblemma`, our two equivalent targets and computational universe fibrancy are mutually derivable.
- **The strong route avoids our obligation.** `sfib_prop` makes fibrancy witnesses unique. As its comment says, the proof therefore only has to identify the part of a bridge in `SFib` that lies in `Type`. Uniqueness takes the place of a comparison between fibrancy structures.
- **It identifies inner identity with outer equality.** For every strongly fibrant type, `sbridge_eqv_eq` in [isstrongfibrant.ny][isf] gives `Br (A .t) a b ≅ eq (A .t) a b`. The higher structure of strongly fibrant types is therefore that of outer equality, which `ua_contract` makes univalent. The route takes its homotopy theory from the outer layer, not from bridges.

  This conflicts with our own semantics. [XXXVII-M](checkpoints/XXXVII-MARKED-AXIS-COALGEBRA.md) and [XXXVIII](checkpoints/CHECKPOINT-XXXVIII.md) interpret outer equality as the diagonal. There `ua_contract` cannot hold, since it would make the identity and the swap of a two-element type equal. And `sbridge_eqv_eq` would make every bridge type of a strongly fibrant type a proposition. Strong fibrancy is therefore a different foundation, not a replacement for our predicate.
- **Its universe operations depend on the axioms.** At level 0 the centre is `(A, rel A)`, and the axioms appear only in the contraction (the comment on `H₀`). One level up, transport in the universe's bridge types moves a correspondence along a square. Its centre comes from `iscontr_of_Br`, which transports the lower centre along the level-0 contractions `e0` and `e1` using `eq.trl2`.

  `eq.trl2` computes only on `rfl`, and those contractions are where `Gel_η`, `ua_contract` (through `eqv_ind`) and `sfib_prop` enter. Bootstrapped as it stands, the proof would therefore leave stuck on axioms exactly the operation our target concerned. A native implementation need not follow this proof, and we do not know whether the authors intend one that avoids it.
- **What the evidence supports.** The strong-fibrancy construction is a candidate internal interpretation of HOTT, conditional on the ambient theory and the four stated axioms. Narya accepting it does not establish consistency, stratification or computational soundness; Narya has `Type : Type`.
- **We missed it.** The strong-fibrancy files are at the very revision our [obstruction note](../obstruction/TECHNICAL-NOTE.md) cites. This repository never mentions them, or `univalence_ee`.

### 1.5 What this means

Our own conclusions from the sources above:

- **Strong fibrancy gives a candidate model, not yet computation.** Its README describes it as a model. Its present construction does not make transport in the universe compute: one level up, that transport is stuck on the axioms. Making the axioms compute might itself need transport in the universe, the operation being defined, but we have not shown that every computational refinement would be circular, and we have not found one that is not.
- **Transport in the universe is the open problem.** Univalence itself is handled: by glue in native HOTT, and for bridges and squares in parametric mode. No source we have checked moves a correspondence along a square by an operation that computes. The strong route defines one, but one level up it is stuck on axioms (section 1.4); the authors' weak-fibrancy file and our own work do not define one. All three stop there.
- **The axioms carry computation in this proof.** `Gel_η`, `ua_contract` and `sfib_prop` feed the universe's higher transports. Whether another implementation can avoid them is the open problem again.
- **The main obstacle** to a computational HOTT is making transport and lifting in the universe compute uniformly in every dimension.

The review that proposed this retrospective listed three outcomes:

1. The authors have a promising mechanism we overlooked.
2. Our problem matches theirs, and we have a plausible strategy for it.
3. Neither, and the investigation is suspended.

The first holds for a model; whether that model can be made to compute is open. The second does not hold. `ComparisonDiagonalLifts` stays paused, and no new target is proposed. Only the authors could tell us whether unpublished work exists; asking them needs the owner's approval (part 4).

## 2. What "definitive" means

The investigation set out to find a definitive computational foundation of homotopy type theory without saying what would count. The owner has now stated the objective:

> A computational formulation of homotopy type theory in which identity and univalence have intrinsic computational rules, without a separately postulated interval or geometric shapes as the fundamental representation of identity.

| Requirement | Kind |
| --- | --- |
| Univalence computes: transport along equivalences, and in the universe in every dimension, follows computation rules, not axioms | Essential |
| Canonicity | Essential |
| Decidable type checking | Essential |
| Higher identity types that are not truncated | Essential |
| A consistent universe hierarchy | Essential |
| No separately postulated interval or shapes as the fundamental representation of identity | Essential, as part of the objective |
| Few primitives, elegance, a practical implementation | Desirable |

Four clarifications:

- **Higher structure is not excluded.** Higher identity types are higher-dimensional in any theory. The objective excludes postulating a geometry first and defining identity from it. Higher structure may arise from identity itself, and a theory may have geometric models.
- **No particular shape is required.** In HOTT an identification between identifications is a square whose other two sides are reflexivities, and iterating identity gives cubes. Narya's documentation says that this structure "emerges automatically" rather than being stipulated ([documentation][narya-cubes]). In the HoTT book, iterated identity types are globular instead. HOTT's choice is well motivated, but nothing we know shows that it is forced.
- **Univalence need not be definitional.** Transport along an equivalence must compute. Making the universe's identity types judgementally equal to types of equivalences is a design choice that the objective does not require. Nor must every law hold judgementally. Canonicity asks that closed terms evaluate, and an eliminator applied to a variable may stay stuck. Which elimination and coherence laws hold judgementally, and which only up to identification, is part of the design: the `J` in Narya's tests, for instance, computes on reflexivity only up to identification (section 3.1).
- **The requirements are tests, not a method.** They say what a finished theory must satisfy, not where it must start. A theory could begin from quite different mathematical objects and recover types, identity and the universe afterwards.

Whether identity and higher structure could themselves arise from a more primitive notion of computation or interaction is open. It is not part of the objective. It may be explored informally under the [research protocol](PROTOCOL.md), but no research on it is active.

We score theories and their implementations separately. Narya, for instance, has `Type : Type`, which HOTT as a theory need not have. Four approaches stand in different relations to the objective:

- **Axiomatic HoTT.** Univalence is an axiom, as in the HoTT book. Bocquet gives a constructive proof of homotopy canonicity for a variant with a cumulative hierarchy of univalent universes and Π-, Σ- and W-types: every closed term of type ℕ is identifiable with a numeral, by a closed term of the identity type ([Bocquet][bocquet]). That is an identification, not a computation rule. `transport (ua e) a` is stuck on the axiom rather than reducing, and type checking cannot use the identification. Axiomatic HoTT does not meet the objective.
- **An interval-free interface over a computational core.** Proofs are written in the HoTT book's notation, and a cubical type theory computes underneath. The cubical library's experimental [HoTT-UF module][hott-uf] hides the cubical machinery in this way. Its header says that function extensionality, propositional truncation and univalence compute, although its univalence example is still marked as to do. Agda 2.6.3's documentation described an earlier version, built on cubical identity types whose `J` computes on `refl`, as "an axiom free version of HoTT/UF which computes properly" ([documentation][agda-263]); later documentation omits it. The interval is still primitive in the core, so this approach does not meet the objective, but it is a practical route.
- **Intrinsic computational HoTT.** This is the objective, and it is open. HOTT is the most developed candidate we know of. It has no interval, its cubes come from iterating identity, and univalence computes for glue types. But no source we have checked gives transport in the universe an operation that computes: Narya does not implement one, the authors' weak-fibrancy construction is unfinished, and their strong-fibrancy construction is stuck on axioms one level up (part 1). What is missing is the operation itself, not only a proof about it. The parametric theory beneath HOTT has a presheaf model and canonicity ([Altenkirch, Chamoun, Kaposi and Shulman][acks]), but without fibrancy or univalence. No source we have checked proves canonicity or decidable type checking for HOTT itself.
- **Cubical type theory.** In the De Morgan variant, univalence is provable ([Cohen, Coquand, Huber and Mörtberg][cchm]) and canonicity holds, so closed terms that use it evaluate ([Huber][huber]). In the cartesian variant with univalent universes, normalisation is proved, so judgemental equality is decidable ([Sterling and Angiuli][sa]). The works cited here do not establish every essential requirement for a single variant, but between them the variants meet each one except the requirement in the objective: identity is defined from a postulated interval. Cubical Agda is a practical implementation.

The first, second and fourth approaches are established or available, and each misses the objective at the point stated. No theory we know of achieves the third.

## 3. Phase by phase

This part rests on the [checkpoint notes](checkpoints/README.md), which begin at XV. For each phase it records the hypothesis, what was established, and why the phase stopped. The notes use the names of their time; the names below are current ones.

### 3.1 Before checkpoint XV

Checkpoints I to XIV have no notes in this repository. Their surviving results:

- **Cubical Agda probes (I–II)** were prepared but never run ([agda/](../agda/README.md)).
- **Native computation (III).** In the tested native HOTT construction, generic forward and backward univalence transport compute judgementally. The derived `J` has typal β, and strict generic β is rejected for that eliminator ([native/](../native/README.md)). The univalence source is Narya's own test file.
- **The indexed M-type obstruction (IV–VI)** refutes, for crisp hypotheses in a modal extension, a componentwise higher-bisimulation principle that the fibrancy repository proposes for indexed M-types ([technical note](../obstruction/TECHNICAL-NOTE.md)).
- **Later checkpoints before XV** left results in the fibrancy development, but no notes.

The review that proposed this retrospective listed "stellar resolution" as a phase. That work belongs to the earlier investigations that preceded this repository, and this retrospective does not cover it.

### 3.2 The phases

- **Explicit fillers in low dimensions (XV–XVI).** Hypothesis: the comparison fibres can be filled cell by cell without eta laws. Established: forward and backward square fillers. Refuted in Narya: a generic outer eta law for projections that forget higher directions. Stopped because finitely many fillers are not a theorem: "A family of external constructions, even if validated at every finite n, is not by itself an internal hereditary inhabitance witness" (XV).
- **An internal boundary tower (XVII–XXI).** Hypothesis: build all comparison fillers from dimension-uniform successor steps. Established: the filler tower and `ComparisonBisimulation` are mutually derivable, and there are projected successors, unconditional fresh local packages and a fibre decomposition. Refuted: generic reconstruction from both projections. Stopped, not refuted: what was missing was "a dimension-polymorphic higher-codata constructor" (XIX), which Narya does not provide.
- **One-sided lifts (XXII–XXV).** Hypothesis: construct `ComparisonDiagonalLifts`, which has "the same provability strength" as the bisimulation (XXII). Established: the fixed-signature interpreter, section lifts given contractible slices, hereditary inhabitance of the input slices, and a reduction to fixed-endpoint transport. Refuted: generic section lifting from pointwise lifts (XXIII), and generic fixed-endpoint transport from ordinary lifts (XXV). XXV also found that Narya's own tests already contained the dependent sum and product fibrancy that XXIV had built.
- **Rebasing comparisons (XXVI–XXX).** Hypothesis: the comparisons' own coherence can realign their endpoint codes. Established: cancellation, rebasing, observation-wise unit and cancellation laws, endpoint replacement and calibration. Each worked only when a base bridge could be chosen rather than given, or when both witnesses were supplied. XXXI changed the objective to extension over a given bridge.
- **Extension over a given bridge, and explicit cubes (XXXI–XXXV).** Established: a successor conditional on fixed-endpoint replacement, and complete forward and backward fillers at dimension three after a refactoring (XXXIV, XXXV). Refuted: the generic successor (XXXI). Direct attempts at the cube exhausted memory without a type error. Stopped by choice: "Rather than indefinitely accumulating separate finite-dimensional fillers, seek an internal dimension-uniform interpretation" (XXXV).
- **A conditional uniform successor (XXXVI–XXXVII).** Established in Narya: a dimension-uniform successor, and hence all fillers and the bisimulation, conditional on two unit laws for the existing replacement algorithms (XXXVI). The unit laws were never proved. Refuted: generic unital replacement, uniform reflection through the forgetful observations (XXXVII-A) and unrestricted trace reflection (XXXVII-G). XXXVII then built external semantics in which the unit laws hold, conditional on an unproved identification with Narya's native codata, and a stratified universe on paper. It stopped when its scope was frozen at XXXVII-N, without a model separating the unit laws from the target.
- **Observation machines (XXXVIII).** Hypothesis: extend a given witness over a given boundary through finite requests, decoders and certificates. Established: assembly and decoder constructions on paper, native calibrations at fixed dimensions, and a decision procedure for crossing certificates in a restricted request language. Stopped at the realisation gap: the weakest realisation interface "is mutually derivable with ComparisonDiagonalLifts" (XXXVIII-N), and the generic inference from certificates to realisation is refuted in Narya.
- **An independent calculus (XXXIX).** Hypothesis: a stratified semantic calculus whose inner identity is independent of native Narya. Every result is on paper or in a finite script; no Narya file changed. Established: identity and universes at the set and groupoid levels, a local coherence compiler with decidable conversion given `J`, an exact eliminator for set actions, and structural actions up to groupoids. Negative: the cofree observation construction cannot generate homotopy beyond the truncation level of its local data (C); `J` at `ua(swap)` is stuck under the obvious rules (E); on an equivalence component that is not contractible, no choice of final structure is natural under all equivalences (J); unrestricted motives make relative equivalence induction false (K); and in the set-valued presheaf setting where every admissible family has invertible restrictions, a closed universe that is itself admissible is constant (L). Stopped when the protocol paused the research.

### 3.3 What the phases add up to

- **Positive.** A checked reduction of the target to two unit laws, complete fillers through dimension three, and external semantics in which the unit laws hold under stated conditions.
- **Negative.** Every refutation checked in Narya is of a generic principle, and each note says that the actual comparison families stay open. The barriers in XXXIX are semantic arguments.
- **Reformulations.** At least four checked results restate the open problem in an equivalent form: the filler tower (XVII), the split form (XXI), diagonal lifts (XXII) and the realisation interface (XXXVIII-N). The protocol now counts such a reformulation as no reason to continue.
- **Advantage over existing theories.** No note claims one. XXXIX measured itself against cubical type theory and declined to claim an alternative: "We should not claim an alternative foundation merely because we can execute one transport operation" (XXXIX-E).
- **Convergence.** The last phases reached the problem that part 1 found upstream, through three results whose scope matters:
  - The cofree observation construction is a homotopy limit, and homotopy limits preserve truncation, so it cannot generate homotopy beyond that of its local data (XXXIX-C). Homotopy colimits are not limited in this way: the circle is the homotopy pushout of two points over a two-element set.
  - On an equivalence component that is not contractible, no choice of final structure is natural under all equivalences (XXXIX-J). The argument concerns a natural choice, not whether each type has such a structure.
  - In the set-valued presheaf setting where every admissible family has invertible restrictions, a closed universe that is itself admissible is constant (XXXIX-L).

  Each constrains a construction we proposed, not HOTT. What remains in each case is transport in a univalent universe.

### 3.4 Method

The phases repeatedly followed one pattern. A new construction was translated into the existing obligation, the structures that obligation needs were rebuilt in its terms, and the original difficulty reappeared. The four reformulations above are instances. So was our reading of other fields before the decision, which judged each idea by whether it already supplied the missing operation. Translating early ensures that every idea is checked against the obligation, but it also stops an idea from changing how the problem is posed. The requirements in part 2 are tests for a finished theory, to be applied at the end, not a filter on which mathematics is worth studying.

## 4. Decision

**Owner's decision, 6 December 2026.** The objective is the one stated in part 2, so having no separately postulated interval is part of it, not a preference. On that objective:

- **The research is suspended, not closed and not refuted.** We have not found the foundation we were looking for, and nothing we have shown rules it out: our negative results (part 3) concern particular constructions, not the objective.
- **HOTT remains the most developed candidate, not the objective.** Its crux is open: transport and lifting in the universe have no operation that computes in every dimension.
- **Nothing is active.** `ComparisonDiagonalLifts` stays paused, no numbered checkpoints are added and no research direction is approved. Nothing else should depend on this research, and this repository stays as a record. Exploration may continue under the [research protocol](PROTOCOL.md); it does not resume the research.
- **What has and has not been examined.** Our work falls into four categories:
  - **Refuted:** the generic principles refuted in Narya and the semantic barriers of XXXIX, each with the scope given in part 3. The actual comparison families stay open.
  - **Investigated without success:** the comparison route (XV–XXXVIII) and the independent calculus (XXXIX).
  - **Read about, with no application found:** ideas from other fields, from higher-dimensional rewriting to model-theoretic amalgamation, discussed in two rounds before this decision. None was developed into a proposal, so none is refuted. Those worth keeping are in the [reading notes](READING.md).
  - **Unexplored:** everything else, which is far larger than what we investigated.
- **Resuming.** Formal research resumes only with a concrete mechanism, theorem or counterexample, our own or published by others, that materially advances the objective in part 2, through HOTT or any other route. Making the universe compute in every dimension without a postulated interval remains the test that any candidate must pass, but a new approach need not start there. A precise hypothesis short of that can be tested as an increment, with the owner's approval. Asking the HOTT authors about unpublished work also needs the owner's approval, but it need not wait for resumption: their answer could itself meet this condition.
- **Practical work need not wait.** An interval-free interface over a cubical core, or a cubical type theory used directly, is available now. Choosing between them, on maturity, libraries, performance and fit, is a separate decision that this retrospective does not make.

[narya]: https://github.com/gwaithimirdain/narya/tree/900e3a04910c3abcc1fd84d68b1f447d6572acdb
[hott-doc]: https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/docs/source/hott.rst
[bootstrap]: https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/lib/hott/fibrancy.ny
[ft]: https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hct-hott.t/fibrant_types.ny
[ua]: https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hct-hott.t/univalence.ny
[ua-ee]: https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hct-hott.t/univalence_ee.ny
[fib]: https://github.com/gwaithimirdain/fibrancy/tree/df1f9252820a218fca2dc90ac1dfc955e24c6689
[univ]: https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/univ.ny
[isf]: https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/isstrongfibrant.ny
[sfu]: https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/sfib_universe.ny
[sfa]: https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/sfib_axioms.ny
[cchm]: https://arxiv.org/abs/1611.02108
[huber]: https://arxiv.org/abs/1607.04156
[sa]: https://arxiv.org/abs/2101.11479
[acks]: https://arxiv.org/abs/2307.06448
[bocquet]: https://arxiv.org/abs/2311.05849
[narya-cubes]: https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/docs/source/observational.rst
[hott-uf]: https://github.com/agda/cubical/blob/23fc07ba1939a2782d256e2aa6f6f04d414ea0d8/Cubical/Experiments/HoTT-UF.agda
[agda-263]: https://agda.readthedocs.io/en/v2.6.3/language/cubical.html#cubical-identity-types-and-computational-hott-uf
