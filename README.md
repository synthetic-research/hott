# Computational HoTT research

This repository preserves the experimental results of the computational HoTT / higher observational type theory investigation through verification checkpoint XV. It is a research development, not a completed proof assistant, an upstream patch, or a new consistency theorem.

Our motivating question is whether a computational foundation for univalent dependent type theory can provide sufficiently strong computation and a usable mathematical proof environment. HOTT/Narya is an investigated candidate; neither it nor any particular geometric model is assumed to be the final answer.

## Results and status

| Location | Result | Evidence |
| --- | --- | --- |
| [native](native/README.md) | Generic forward and backward univalence transport computes judgmentally in the tested native HOTT construction. Generic strict J beta for the tested derived eliminator is rejected; typal beta is accepted. | Checkpoint III: five positive and two expected negative invocations. |
| [obstruction](obstruction/TECHNICAL-NOTE.md) | Universal indexed M-type comparison forces outer uniqueness and inverse transport; the forward-only principle has a crisp modal refutation. Restricted strict-label tree lifting has a necessary and sufficient criterion given selected branches. | Checkpoint VI: six positive and one expected negative invocation. |
| [fibrancy](fibrancy/README.md) | Forward/reverse specialised transfer, arbitrary relative bridge fillers, dimension-uniform local sections, Total characterisation and exact fibre-fibrancy criterion. Conditional complete comparison via explicit outer retraction laws. | Checkpoint XIV: 27 positive and three expected negative invocations. |
| [fibrancy/tests/square15.ny](fibrancy/tests/square15.ny) | Complete forward square at arbitrary compatible prescribed boundaries, with two directional conversion laws. | Checkpoint XV: focused report. |
| [fibrancy/tests/root_eta.ny](fibrancy/tests/root_eta.ny) | Internal nonmodal refutation of any outer left inverse for a specific higher-codata projection. This is not a refutation of the specialised fibrancy eta laws. | Checkpoint XV: focused report. |
| [agda](agda/README.md) | Cubical Agda typal, generic strict and closed strict computation probes. | Prepared but **not independently executed**. |

The cumulative source suite in fibrancy incorporates checkpoints VII–XV. The native and obstruction suites are separate because their modes and definitions differ. Four original JSON execution reports are retained; the XV focused run has three positive and two negative cases, including two repeated negative probes. File and declaration names were normalised after these runs: snake_case for file names and terms (constructions and proofs alike), PascalCase for types and type families, and UK spelling such as fibre and centre. Names that mirror upstream definitions keep their upstream spelling (isFibrant, isBisim, isContr, eq). The reports keep the names they ran with, as does the checkpoint-xv-import tag: it marks the imported snapshot, which `verify.py replay` runs them on. These are invocation counts, not counts of independent mathematical theorems. Inherited candidate comments refer to the earlier stage of the work and are superseded by the actual reports. Source fragments and historical reports are preserved for reproducibility, not as a claim that every exploratory intermediate was independently checked.

## Working on the proofs

Use Narya directly. For day-to-day work, build it natively at the pinned revision 900e3a04 by following Narya's [instructions for compiling from source](https://narya.readthedocs.io/en/latest/installation.html) (OCaml 5.3 with opam and dune); `narya -version` should then name that commit. Run it from a suite's tests directory with the file's flag set from [tests.json](tests.json), for example:

    cd fibrancy/tests
    narya -parametric -direction p,rel,Br inner_criterion.ny

The flag set `hott` means no flags, `parametric` is `-parametric -direction p,rel,Br`, and `modal` adds `-discrete-spatial`. Narya also rewrites each file named on its command line in its own layout, the one this repository uses (see [Layout](#layout)), unless the file has errors. It keeps the previous text as `<file>.bak.N`, which Git ignores. Pass `-no-reformat` to keep the file as it is.

Narya saves each file it checks as a compiled `.nyo` file, which Git ignores, and reuses it while the file and its imports are unchanged, so rechecking after an edit is fast. Its cache does not distinguish mode theories, though: a file compiled with `-discrete-spatial` is reused in a session without it, and the other way round, even where it would not typecheck. In obstruction/tests, where modal and non-modal files share imports, run the modal files with `-source-only -no-write-compiled` so that they neither read nor leave compiled files. The two commands below never use the cache.

To add a file, list it in tests.json with its flag set. An expected rejection also names its probe constant, the error code, and text the error must contain.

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

CI does not replay the archived runs. Replay reads the sources and the archived reports from the checkpoint-xv-import tag, so only a change to verify.py can change its result: after changing verify.py, run `python3 verify.py replay` by hand.

## Open research obligations

- Reverse arbitrary square and dimension-uniform assembly of the complete comparison fibres; an external family of finite-dimensional fillers does not itself yield an internal Total witness.
- Unconditional specialised higher bisimulation and bridge-fibrancy representation comparison; internal universe fibrancy remains open. Neither FibreEta nor BackEta is proved or refuted for its specialised fibre.
- Nonmodal refutation or a justified interpretation into the modal extension for the exact indexed M-type theorem.
- Independent metatheory: productivity, positivity, consistency, stratified universes, and the relevant soundness of higher codatatypes. Narya's acceptance is an elaboration/type-checking result, not an independent certificate of these properties.
- Execute Cubical Agda, compare other computational benchmarks, and establish publication novelty.

## Provenance

Exact revisions and CI identifiers are in [pins.json](pins.json). Native univalence and J declarations are derived from [Narya's pinned HOTT tests](https://github.com/gwaithimirdain/narya/tree/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hott.t). The outer equality fragment and specialised comparison signatures originate in [Shulman's fibrancy development](https://github.com/gwaithimirdain/fibrancy/tree/df1f9252820a218fca2dc90ac1dfc955e24c6689); the exact original indexed comparison is in bisim.ny. The remaining source is our standalone reconstruction; no upstream repository has been modified.

The branch is a research snapshot, not a proposed upstream contribution or a publication-priority claim.

## Checkpoint XVII continuation

See [checkpoint XVI](fibrancy/CHECKPOINT-XVI.md) for the complete reverse square and [checkpoint XVII](fibrancy/CHECKPOINT-XVII.md) for the internal boundary tower, uniform reverse selection and exact equivalence of provability between the specialised higher bisimulation and a dimension-indexed filler interface. The latter interface is not yet inhabited unconditionally. The pinned Narya reference workflow checks the current registered sources; compiler acceptance is not an independent metatheory certificate.

## Checkpoint XVIII continuation

[Checkpoint XVIII](fibrancy/CHECKPOINT-XVIII.md) establishes internal dimension-uniform projected successors for the forward and reverse comparison families, via boundary representations, split-section filling, product closure and axis rotation. The full successor assembly with its fresh observations and independent productivity remain open; this is not yet unconditional higher bisimulation.

## Checkpoint XIX continuation

[Checkpoint XIX](fibrancy/CHECKPOINT-XIX.md) internalises fresh-direction boundary interchange, local packages and compatible parameterised recursive child-state transitions at arbitrary internal depth. The joint Root counterexample rules out generic outer reconstruction even from both square projections. Variable-depth dependent reverse alignment and full higher-codata assembly remain open.

## Checkpoint XX continuation

[Checkpoint XX](fibrancy/CHECKPOINT-XX.md) integrates fixed-A contractible dependent selections with the actual fresh parameter grid, proves internal factorisation of decorated maps through parameter changes, and constructs the reverse first-component path request. The full dependent comparison assembler and its productivity remain open.

## Checkpoint XXI continuation

[Checkpoint XXI](fibrancy/CHECKPOINT-XXI.md) proves the internal dependent-sum decomposition of the full forward and reverse comparison boundary fibres over their actual first projections, identifies the dependent comparison code with the fibre of that projection, and connects the reverse fresh path requests to the exact second-component type. The first and dependent comparison sections, variable-dimensional higher-codata assembly and independent productivity remain open.

## Checkpoint XXII continuation

[Checkpoint XXII](fibrancy/CHECKPOINT-XXII.md) constructs a fixed-signature higher fibrancy interpreter and an exact one-sided lift criterion for the actual forward and reverse comparison towers. Uniform one-sided lifts remain an open input; the interpreter does not prove unconditional higher bisimulation. A negative control rejects judgmental eta of the full method-forwarding comatch.
