# Computational HoTT research

This repository preserves the experimental results of the computational HoTT / higher observational type theory investigation through verification checkpoint XV. It is a research development, not a completed proof assistant, an upstream patch, or a new consistency theorem.

Our motivating question is whether a computational foundation for univalent dependent type theory can provide sufficiently strong computation and a usable mathematical proof environment. HOTT/Narya is an investigated candidate; neither it nor any particular geometric model is assumed to be the final answer.

## Results and status

| Location | Result | Evidence |
| --- | --- | --- |
| [native](native/README.md) | Generic forward and backward univalence transport computes judgmentally in the tested native HOTT construction. Generic strict J beta for the tested derived eliminator is rejected; typal beta is accepted. | Checkpoint III: five positive and two expected negative invocations. |
| [obstruction](obstruction/TECHNICAL-NOTE.md) | Universal indexed M-type comparison forces outer uniqueness and inverse transport; the forward-only principle has a crisp modal refutation. Restricted strict-label tree lifting has a necessary and sufficient criterion given selected branches. | Checkpoint VI: six positive and one expected negative invocation. |
| [fibrancy](fibrancy/README.md) | Forward/reverse specialized transfer, arbitrary relative bridge fillers, dimension-uniform local sections, Total characterization and exact fibre-fibrancy criterion. Conditional complete comparison via explicit outer retraction laws. | Checkpoint XIV: 27 positive and three expected negative invocations. |
| [fibrancy/tests/square15.ny](fibrancy/tests/square15.ny) | Complete forward square at arbitrary compatible prescribed boundaries, with two directional conversion laws. | Checkpoint XV: focused report. |
| [fibrancy/tests/root_eta.ny](fibrancy/tests/root_eta.ny) | Internal nonmodal refutation of any outer left inverse for a specific higher-codata projection. This is not a refutation of the specialized fibrancy eta laws. | Checkpoint XV: focused report. |
| [agda](agda/README.md) | Cubical Agda typal, generic strict and closed strict computation probes. | Prepared but **not independently executed**. |

The cumulative source suite in fibrancy incorporates checkpoints VII–XV. The native and obstruction suites are separate because their modes and definitions differ. Four original JSON execution reports are retained; the XV focused run has three positive and two negative cases, including two repeated negative probes. File and declaration names were normalised after these runs: snake_case for file names and terms (constructions and proofs alike), PascalCase for types and type families, and UK spelling such as fibre and centre. Names that mirror upstream definitions keep their upstream spelling (isFibrant, isBisim, isContr, eq). The reports keep the names they ran with, and verify.py maps them to the current ones. These are invocation counts, not counts of independent mathematical theorems. Inherited candidate comments refer to the earlier stage of the work and are superseded by the actual reports. Source fragments and historical reports are preserved for reproducibility, not as a claim that every exploratory intermediate was independently checked.

## Reproduction

1. Obtain the pinned Narya Linux x86-64 static executable, revision 900e3a04. It was built by [upstream CI run 47229636239](https://github.com/gwaithimirdain/narya/actions/runs/47229636239), whose artifact (ID 15786391998, archive SHA-256 0007b7d132138a432dd6e3032e08503dc62287ed53ed63c1522c783a08a3b4f9) has since expired. The same release tarball, retrieved from Narya's site on 2026-12-05, is attached to this repository's [checkpoint-xv-import release](https://github.com/synthetic-research/hott/releases/tag/checkpoint-xv-import) together with Narya's source at that revision. Extract narya-900e3a0-20261203/narya from narya-900e3a0-20261203-linux-x86_64-static.tar.gz (SHA-256 1a0e91f88244fc3cfacd5a4a34aa5bf7ccf3254cb1f808192efd21f420d10479). The executable SHA-256 must match aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d. On machines other than x86-64 Linux it needs emulation.
2. From the repository root run:

       python3 verify.py /absolute/path/to/narya

   Use --suite native, obstruction, fibrancy, or square for focused replay. A new report goes to verification_run.json by default. The report is written when the run stops; its `complete` and `passed` fields record whether every selected case ran and matched. The runner checks the executable, the imported native univalence blob, and the test sources and archived reports listed in SHA256SUMS (`sha256sum -c SHA256SUMS` checks the same files). It rejects axioms and holes in the test sources and matches archived declaration diagnostics. It accepts an expected conversion error only if it is the single error, is reported in the probe file itself, and every archived declaration before it is still defined. It does not overwrite the four archived reports. No network installation or binary download is performed by the runner.
3. The Agda probes have independent instructions in agda/README.md; do not interpret an unexecuted probe as a rejection.

## Open research obligations

- Reverse arbitrary square and dimension-uniform assembly of the complete comparison fibres; an external family of finite-dimensional fillers does not itself yield an internal Total witness.
- Unconditional specialized higher bisimulation and bridge-fibrancy representation comparison; internal universe fibrancy remains open. Neither FibreEta nor BackEta is proved or refuted for its specialized fibre.
- Nonmodal refutation or a justified interpretation into the modal extension for the exact indexed M-type theorem.
- Independent metatheory: productivity, positivity, consistency, stratified universes, and the relevant soundness of higher codatatypes. Narya's acceptance is an elaboration/type-checking result, not an independent certificate of these properties.
- Execute Cubical Agda, compare other computational benchmarks, and establish publication novelty.

## Provenance

Exact revisions and CI identifiers are in [pins.json](pins.json). Native univalence and J declarations are derived from [Narya's pinned HOTT tests](https://github.com/gwaithimirdain/narya/tree/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hott.t). The outer equality fragment and specialized comparison signatures originate in [Shulman's fibrancy development](https://github.com/gwaithimirdain/fibrancy/tree/df1f9252820a218fca2dc90ac1dfc955e24c6689); the exact original indexed comparison is in bisim.ny. The remaining source is our standalone reconstruction; no upstream repository has been modified.

The branch is a research snapshot, not a proposed upstream contribution or a publication-priority claim.
