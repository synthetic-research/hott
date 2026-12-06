# Computational HoTT research

A formal investigation of computational univalent dependent type theory, with higher observational type theory (HOTT/Narya) as a candidate. This is a research development, not a completed proof assistant, a proof of consistency, or a claim that a particular geometric model is the final foundation.

## Principal mathematical result

The [fibrancy development](fibrancy/README.md) establishes **mutual derivability** between the internal one-sided comparison lifting criterion and the specialised higher bisimulation statement:

    ComparisonDiagonalLifts  <=>  FibBisimulation

Both directions are checked in [diagonal_lifts.ny](fibrancy/comparison/diagonal_lifts.ny). This is not an equivalence of witness types and neither type has an unconditional inhabitant established here.

**Current research target:** construct `ComparisonDiagonalLifts`. At any internal dimension, for either comparison family, extend a prescribed witness over an arbitrary bridge of boundary states, choosing the opposite witness and a complete compatible bridge together. The fixed-signature interpreter [closed_lift_presentation.ny](fibrancy/boundary/closed_lift_presentation.ny) interprets such lift data and full relative-fibre representations into actual fibrancy witnesses, without a variable-dimensional comatch. No new axiom or proof hole is introduced for the open target.

The [one-sided section-lift construction](research/checkpoints/CHECKPOINT-XXIII.md) extends the actual forward projected Step at variable depth using same-depth comparison lifts when the complete related-input slices are outer-contractible. A checked counterexample rules out generic closure of one-sided lifts under arbitrary dependent section formation, even with an inhabited constant pointwise family and identity input equivalences. The unrestricted comparison lift problem remains open.

[Checkpoint XXIV](research/checkpoints/CHECKPOINT-XXIV.md) constructs hereditary inhabitance of the complete slices of a fibrant relation, and fixed-signature dependent sum and function fibrancy. The actual forward projected Step input slices are hereditarily inhabited at every internal dimension without comparison lifts. Same-depth lifts yield coherent choice squares; full forward and reverse projected Step lifts without the outer-contractibility restriction are constructed under the stronger hypothesis of full pointwise comparison-fibre fibrancy. The remaining task is to obtain the required relative-output transport from the weaker ordinary comparison lift data or the specialised comparison structure.

[Checkpoint XXV](research/checkpoints/CHECKPOINT-XXV.md) isolates transport of the relative witness with one endpoint state and value fixed. Both projected Step extensions now use ordinary same-depth lifts plus this restricted transport, not full output fibrancy; at depth zero the existing bridge fillers supply the transport without importing the square fillers. A weak-fibrancy family gives a nonmodal counterexample to deriving even the transport-only interface from ordinary lifts in general. This does not refute the specialised comparison construction or the narrower operation on bridges arising from the actual Total input slices.

[Checkpoint XXVI](research/checkpoints/CHECKPOINT-XXVI.md) constructs full identity comparisons by cancelling a common source or target of actual FibIso witnesses, and rebases comparison codes by pre- and postcomposition with identity comparisons. The arbitrary-depth action preserves the specified new first witness and produces a full comparison at the composed boundary. Local proof-pair unit laws hold, but the whole-codata judgmental unit law is rejected. This does not construct fixed-opposite transport on independently prescribed comparison boundaries.

[Checkpoint XXVII](research/checkpoints/CHECKPOINT-XXVII.md) constructs recursive cancellation and unit laws for comparison codes using observation-wise equality, and replaces the prescribed endpoint codes of an actual relative comparison while keeping the full bridge of mathematical data fixed. Relative composition with cancellation now restores the original independently prescribed codes when the required relative identity comparison is supplied. The first-projection maps are preserved through arbitrary additional boundary axes. Existence of the requisite identity comparisons for the actual Total input slices remains open.

[Checkpoint XXVIII](research/checkpoints/CHECKPOINT-XXVIII.md) constructs the new relative fibrancy bridge and its compatible identity comparison together, starting from an existing bridge and the two endpoint identity comparisons over fixed mathematical states. This eliminates the independent relative identity-code input of XXVII for that case. Both full comparison endpoint replacements retain every present observation, with the entire longitudinal Step projection preserved through arbitrary additional boundary axes. The new relative first bridge is chosen, not independently prescribed; the additional boundary data must belong to the patch domain. Transport along the actual Total input slices can change the underlying comparison states, and remains unresolved.

[Checkpoint XXIX](research/checkpoints/CHECKPOINT-XXIX.md) supplies the compatible endpoint patch input uniformly from an existing complete relative witness and independently prescribed replacement endpoint values. Complete axis and product pack/unpack maps have outer roundtrip laws; the resulting operation is expressed directly at the ordinary outermost boundary axis, recovering both exact requested endpoint states and witnesses at arbitrary internal dimension. It chooses a new base bridge. In particular the bridge-depth side laws expose the other two faces as patches with unchanged endpoint values, not necessarily the original faces. The fixed-base-bridge lifting problem remains open.

[Checkpoint XXX](research/checkpoints/CHECKPOINT-XXX.md) constructs recursive observational self-cancellation laws and exact relative identity comparisons between the first bridges of two independently given full comparison witnesses on the same boundary. The latter have the literal identity comparison codes at their two endpoints, without changing either prescribed first bridge. Uniform paired-boundary packing supplies the complete calibration at arbitrary internal depth, with both first projections recovered by whole-map equalities and compatible self-normalization data on its prescribed faces. Applying this normalization to all proper faces while preserving an arbitrary prescribed base bridge remains open; the whole-code judgmental self-cancellation law is rejected.

[Checkpoint XXXI](research/checkpoints/CHECKPOINT-XXXI.md) constructs fixed-base endpoint replacement for the actual comparison families at depth zero and a section extension algorithm using only chosen related inputs, ordinary lifts and local endpoint replacement, without transport along varying input states. A section at any depth provides a seed along an arbitrary prescribed base bridge; extending that seed by replacing both endpoints would suffice for a successor filler. A new internal obstruction shows that complete lower-depth fillers and depth-zero endpoint replacement do not imply even next-depth one-sided extension with the opposite witness freely chosen, despite an explicit seed at the prescribed bridge. The specialised higher extension remains open.

[Checkpoint XXXII](research/checkpoints/CHECKPOINT-XXXII.md) constructs mutually inverse packing and unpacking of two independent complete fresh endpoint grids, with a naturality law for pointwise maps at arbitrary internal dimension. The actual forward child and reverse inverse-image requests admit this simpler input representation. The attempted full forward cube comatch did not complete within local resource bounds; no cube filler or higher successor is claimed.

[Checkpoint XXXIII](research/checkpoints/CHECKPOINT-XXXIII.md) constructs the complete first fibrancy component of an arbitrary forward cube from a depth-two full comparison section. All twenty clauses check, with concrete unconditional fresh local providers and a recursive fresh child. Present methods use the actual higher action of rotated square sections. A separate conditional full assembly checks all forty clauses when an existing cube supplies the fresh methods. The independent recursive dependent comparison component remains resource-blocked, so no full depth-three filler is claimed.

[Checkpoint XXXIV](research/checkpoints/CHECKPOINT-XXXIV.md) obtains a complete closed forward depth-three filler, `forward_cube_fill : FillAt d3 ForwardFamily`, by parameterising the comparison type over the child-equivalence constructor and carrying that parameter in the mathematical state. Both recursive cube components check; parameterised fillers at depths zero, one and two supply its input, and an identity-fibre representation specialises back to the original family. The existing FibIso name and signature are retained as the specialisation to next; full regression CI is required for the foundational definition change. The reverse cube, dimension-uniform construction and independent metatheory remain open.

[Checkpoint XXXV](research/checkpoints/CHECKPOINT-XXXV.md) constructs the complete closed reverse cube, `backward_cube_fill : FillAt back_d3 BackwardFamily`. The same NextIso parameterisation suffices, with no further foundational change: outer path induction defines the relative child equivalence, and a contractible complete grid over fixed source inputs aligns the first component before each recursive comparison call. Both full comparison families now have checked fillers through depth three. XXXIV regression CI passed all 152 cases. The arbitrary-dimensional successor and independent metatheory remain open.

## Established results and available theory

| Development | Checked result and scope |
| --- | --- |
| [Native computation](native/README.md) | Generic forward and backward univalence transport compute judgmentally in the tested native HOTT construction; the tested derived J has typal beta but not the proposed generic strict beta. |
| [Indexed M-type obstruction](obstruction/TECHNICAL-NOTE.md) | The universal comparison forces outer uniqueness and inverse transport; a crisp modal counterexample refutes the forward-only principle. Restricted strict-label lifting has a criterion with selected branches. |
| [Fibrancy](fibrancy/README.md) | Specialised transfer, complete arbitrary-boundary forward and reverse bridge and square fillers, hereditary inhabitance of local packages, exact fibre-fibrancy and internal all-dimensional filling criteria, and the fixed-signature one-sided lift criterion. |
| [Higher-codata obstructions](fibrancy/obstructions/) | Internal nonmodal refutations of a generic outer left inverse for particular forgetful projections, including the joint square projections. These do not refute the specialised eta laws or an assembler retaining fresh observations. |
| [Cubical Agda probes](agda/README.md) | Prepared but not independently executed. |

The primary argument and its source-level dependencies are described in [fibrancy/README.md](fibrancy/README.md). Supporting theory and alternative approaches remain in the library even when they are not imported by the principal criterion. [Historical checkpoints](research/checkpoints/README.md) preserve the research chronology; archived reports and their tagged replay snapshot remain unchanged. Invocation counts are not counts of independent mathematical theorems.

## Working on the proofs

Use Narya directly. For day-to-day work, build it natively at the pinned revision 900e3a04 by following Narya's [instructions for compiling from source](https://narya.readthedocs.io/en/latest/installation.html) (OCaml 5.3 with opam and dune); `narya -version` should then name that commit. Run it from the suite root with the file's flag set from [tests.json](tests.json), for example:

    cd fibrancy
    narya -parametric -direction p,rel,Br -source-only -no-write-compiled comparison/diagonal_lifts.ny

The flag set `hott` means no flags, `parametric` is `-parametric -direction p,rel,Br`, and `modal` adds `-discrete-spatial`. Narya also rewrites each file named on its command line in its own layout, the one this repository uses (see [Layout](#layout)), unless the file has errors. It keeps the previous text as `<file>.bak.N`, which Git ignores. Pass `-no-reformat` to keep the file as it is.

Narya saves each file it checks as a compiled `.nyo` file, which Git ignores, and reuses it while the file and its imports are unchanged, so rechecking after an edit is fast. Its cache does not distinguish mode theories, though: a file compiled with `-discrete-spatial` is reused in a session without it, and the other way round, even where it would not typecheck. In obstruction/tests, where modal and non-modal files share imports, run the modal files with `-source-only -no-write-compiled` so that they neither read nor leave compiled files. The two commands below never use the cache.

To add a file, list its path relative to the suite root in tests.json with its flag set. All `.ny` files anywhere in the repository must be registered. An expected rejection also names its probe constant, the error code, and text the error must contain.

## Layout

The Narya sources are in the layout of Narya's own formatter at the pinned revision. Narya fits lines into 75 columns where it can; neither the width nor the indentation can be changed. To lay out every file listed in tests.json, each with its flag set, run

    python3 verify.py format /absolute/path/to/narya

With `--check` it changes nothing, and fails with a short diff of each file that is not in that layout. Narya does not rewrite a file it rejects, so the expected rejections keep their own layout. Another Narya revision may lay code out differently, so `format`, like `check`, refuses one unless you pass `--any-revision`.

The Python files follow [ruff](https://docs.astral.sh/ruff/)'s linter and formatter, with the settings in ruff.toml: run `ruff check` and `ruff format`.

## Checking the current sources

    python3 verify.py check /absolute/path/to/narya

This checks every file listed in tests.json from source: one Narya process for each suite and flag set, which loads each shared import once, and one process for each expected rejection. If a group fails, its files are checked one at a time to find which. The command refuses a Narya whose `-version` names a revision other than the one in pins.json, unless you pass `--any-revision`; the report then records a compatibility run, not reference verification. It also refuses axioms and holes in the sources, `.ny` files missing from tests.json, and a file that no longer matches the upstream copy recorded for it in tests.json, such as native/tests/univalence.ny. An expected rejection passes only if its single error is the named one, in that file, with the given text, and its probe constant is not defined. The report, verification_check.json, records the compiler, the Git commit and any uncommitted changes, each file's SHA-256, and Narya's full output. Use `--suite native`, `obstruction` or `fibrancy` to check one suite.

## Replaying the archived runs

1. Obtain the pinned Narya Linux x86-64 static executable, revision 900e3a04. It was built by [upstream CI run 47229636239](https://github.com/gwaithimirdain/narya/actions/runs/47229636239), whose artifact (ID 15786391998, archive SHA-256 0007b7d132138a432dd6e3032e08503dc62287ed53ed63c1522c783a08a3b4f9) has since expired. The same release tarball, retrieved from Narya's site on 2026-12-05, is attached to this repository's [checkpoint-xv-import release](https://github.com/synthetic-research/hott/releases/tag/checkpoint-xv-import) together with Narya's source at that revision. Extract narya-900e3a0-20261203/narya from narya-900e3a0-20261203-linux-x86_64-static.tar.gz (SHA-256 1a0e91f88244fc3cfacd5a4a34aa5bf7ccf3254cb1f808192efd21f420d10479). The executable SHA-256 must match aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d. On machines other than x86-64 Linux it needs emulation.
2. From the repository root run:

       python3 verify.py replay /absolute/path/to/narya

   This reruns every case of the four archived reports with the exact executable they record, against the sources at the checkpoint-xv-import tag, which must still name commit 0209179, unpacked into a temporary directory. A case passes only if it reproduces its archived outcome: every declaration the archived log reports is defined again, an accepted file reports no errors, holes or axioms, and an expected conversion error is the single error, in the probe file itself, with the expected text. Use `--suite native`, `obstruction`, `fibrancy` or `square` for one archived report. The report goes to verification_replay.json and is written when the run stops; its `complete` and `passed` fields record whether every selected case ran and matched. The runner downloads nothing and never changes the archived reports.
3. The Agda probes have independent instructions in agda/README.md; do not interpret an unexecuted probe as a rejection.

## Continuous integration

[.github/workflows/ci.yml](.github/workflows/ci.yml) runs two jobs on every pull request and every push to main, on GitHub's x86-64 Linux runners with the pinned static executable from the checkpoint-xv-import release:

- lint: ruff's linter and formatter, and `python3 verify.py format --check`;
- check: `python3 verify.py check`, keeping its report as an artifact of the run.

The single standard CI workflow replaces the earlier duplicate reference workflow. Its manual dispatch offers an opt-in, one-day reproduction bundle containing the pinned executable and sources **only when the repository is private**. No such bundle is uploaded on routine runs or from this public repository. The existing mirrored release and its provenance are unchanged; this does not resolve public redistribution licensing questions.

On pull requests that change `verify.py`, the check job also replays the archived runs and preserves the replay report. Replay reads the sources and archived reports from the checkpoint-xv-import tag, independently of the current directory layout. It can also be run locally as described above.

## Open research obligations

- Construct uniform one-sided lifts without assuming next-depth full fillers. The earlier dimension-indexed projected, fresh and dependent assembly results are potential ingredients, not a proof of this target.
- Unconditional specialised higher bisimulation, bridge-fibrancy representation comparison, and universe fibrancy. Neither specialised FibreEta nor BackEta is proved or refuted.
- Nonmodal refutation or justified modal interpretation of the exact indexed M-type theorem.
- Independent productivity, positivity, consistency, stratified universes, and soundness of higher codatatypes. Pinned compiler acceptance is not an independent metatheory certificate.
- Execute the Cubical Agda probes, compare computational benchmarks, and establish publication novelty.

## Provenance

Exact revisions and CI identifiers are in [pins.json](pins.json). Native univalence and J declarations are derived from [Narya's pinned HOTT tests](https://github.com/gwaithimirdain/narya/tree/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hott.t). The outer equality fragment and specialised comparison signatures originate in [Shulman's fibrancy development](https://github.com/gwaithimirdain/fibrancy/tree/df1f9252820a218fca2dc90ac1dfc955e24c6689); the exact original indexed comparison is in bisim.ny. The remaining source is our standalone reconstruction. No upstream repository has been modified.

The tagged checkpoint-xv-import snapshot retains the original names and sources on which the archived reports ran. Current source names use snake_case for files and terms, PascalCase for types and type families, and UK spelling such as fibre and centre; upstream names are retained where appropriate. The development is not a publication-priority claim.
