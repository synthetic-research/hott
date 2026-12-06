# Retrospective of the computational HoTT investigation

Draft of 6 December 2026. Parts 1, 2 and 4 are written, and part 3 is deferred. It authorises no research, and its decision awaits the owner's answer to the question in part 2.

This retrospective covers the whole investigation and ends with a decision on whether and how to continue, as the [research protocol](PROTOCOL.md) requires. It starts by comparing our target with what the authors of higher observational type theory (HOTT) have built themselves, because that comparison decides whether the target is worth pursuing at all.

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

- **Strong fibrancy is a model, not a route to computation.** Its README describes it as a model. As written, its universe transport one level up is stuck on the axioms. Making those axioms compute would itself need transport in the universe, which is the operation being defined. As far as we can see, that is circular.
- **Transport in the universe is the open problem.** Univalence itself is handled: by glue in native HOTT, and for bridges and squares in parametric mode. No source we have checked moves a correspondence along a square, let alone along higher cubes uniformly in dimension. Our work, the authors' weak-fibrancy file and their strong route all stop there.
- **The axioms carry computation in this proof.** `Gel_η`, `ua_contract` and `sfib_prop` feed the universe's higher transports. Whether another implementation can avoid them is the open problem again.
- **The main obstacle** to a computational HOTT is making transport and lifting in the universe compute uniformly in every dimension.

The review that proposed this retrospective listed three outcomes:

1. The authors have a promising mechanism we overlooked.
2. Our problem matches theirs, and we have a plausible strategy for it.
3. Neither, and the investigation is suspended.

The first holds only for a model, not for computation. The second does not hold. `ComparisonDiagonalLifts` stays paused, and no new target is proposed. Only the authors could tell us whether unpublished work exists, and that matters only if the investigation resumes.

## 2. What "definitive" means

The investigation set out to find a definitive computational foundation of homotopy type theory without saying what would count. We separate three kinds of requirement:

| Requirement | Kind |
| --- | --- |
| Univalence that computes | Essential |
| Canonicity | Essential |
| Decidable type checking | Essential |
| Higher identity types that are not truncated | Essential |
| A consistent universe hierarchy | Essential |
| No primitive interval or chosen cube shapes | The original preference; the owner decides whether it is essential |
| Few primitives, elegance, a practical implementation | Desirable |

We score theories and their implementations separately. Narya, for instance, has `Type : Type`, which HOTT as a theory need not have.

- **Cubical type theories come closest.** Univalence is provable and computes ([Cohen, Coquand, Huber and Mörtberg][cchm]), and canonicity holds ([Huber][huber]). For the cartesian variant with univalent universes, normalisation is proved, so judgemental equality is decidable ([Sterling and Angiuli][sa]). These results are for different variants. Cubical Agda is a practical implementation. Cubical type theories fail only the original preference: the interval and cube shapes are primitive.
- **HOTT meets the original preference.** It has no interval, and its identity types are defined by observation. The parametric theory beneath it has a presheaf model and canonicity ([Altenkirch, Chamoun, Kaposi and Shulman][acks]), but that theory has no fibrancy or univalence. For HOTT itself, univalence computes for glue types, but transport in the universe is open (part 1), and no source we have checked proves canonicity or decidable type checking.

## 3. Phase by phase (deferred)

The decision below does not depend on this part. If the investigation resumes, record for each phase its hypothesis, what it established, why it stopped and whether it gave an advantage over an existing theory. The review's list of phases still has to be checked against the checkpoint notes:

- stellar resolution;
- native higher codata;
- observation machines (XXXVIII);
- the independent groupoid calculus and restriction-invertible families (XXXIX).

## 4. Decision

Both answers to the open question in part 2 stop the research work. They differ in what we conclude.

- **If "no primitive interval" is a preference,** the cubical type theories already meet the essential requirements, so the investigation's question is answered. HOTT's remaining advantage does not justify an open problem without a strategy. The investigation closes, and this repository stays as a record.
- **If it is essential,** HOTT is the only candidate we know of, and its crux is open: transport in the universe, uniformly in dimension. We have no strategy for it, and none appears in the sources we checked. The investigation is suspended. It resumes only with a positive hypothesis about the universe that passes the [research protocol](PROTOCOL.md), or when progress on it is published.

In either case `ComparisonDiagonalLifts` stays paused, no numbered checkpoints are added, and nothing else should depend on this research. Asking the HOTT authors about unpublished work is worthwhile only if the investigation resumes.

**Owner's decision:** to be recorded here.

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
