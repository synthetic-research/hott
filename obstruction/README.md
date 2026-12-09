# Indexed M-type obstruction

See TECHNICAL-NOTE.md for the consolidated technical argument and bibliography. This directory is independent of prior checkpoint ZIPs and contains all imported source files. results.json is the archived checkpoint VI report. The directory does not run on its own: run.py calls `../verify.py replay`, which writes a new report to ../verification_replay.json. The compiler is not bundled.

Pinned compiler: Narya revision 900e3a04, build dated 2026-12-03, from https://github.com/gwaithimirdain/narya/actions/runs/47229636239, whose artifact has since expired; the root README says where to obtain the binary now. SHA-256: `aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d`. From the repository root, run `python3 verify.py replay /absolute/path/to/narya --suite obstruction` (`python3 obstruction/run.py /absolute/path/to/narya` is equivalent).

Checkpoint VI added tests/selected_branch_criterion.ny (then tests/repair.ny). `sufficient_selected` checks non-indexed strict-label lifting under outer uniqueness and selected branch witnesses; `necessary` is the other implication. `reverse_bisim`, `unique_right_partner`, `forward_inverse` and `contr_from_hereditary_forward` strengthen the exact indexed theorem's collapse to require only IndexedForwardLifting. In the current run, six positive files passed and the negative conversion probe failed as intended. The complete prior indexed and modal proofs are also rerun. The initial failed direct dependent match was replaced by an explicit outer transport (cast_source).

Limitations: modal crisp refutations are not a nonmodal negation. Productivity, stratification and soundness are not certified by this compiler. The literature search is preliminary. No repo edits and no Agda execution.

## Proof development (9 December 2026)

[Ordinary lifting proofs](ORDINARY-LIFTING.md) strengthen the tree criterion using finite words, prove finality of the constant-branch tree/comparison objects in extensional semantics, and give a sufficient dependent indexed forward-lifting theorem from contractions of complete backward branch-witness fibres, assuming ordinary indexed final coalgebras. [Presheaf counterexample](PRESHEAF-COUNTEREXAMPLE.md) constructs the codiscrete two-point object and an explicit ordinary semantic counterexample without modal type formation. Neither supplies a sound interpretation of all Narya higher codata or the full higher bisimulation theorem. New proofs are paper-level, not independently mechanized; no native code changes.

[Higher lifting](HIGHER-LIFTING.md) applies existing contr_pair_bridge to uniform complete branch contractions, audits upstream coinductive extensionality axioms, and proves a semantic boundary-extension theorem via terminal sequences and invertible branch projections with mono-lifting label projections. It provides a positive example and distinguishes existence of fillers from coherent choice. Written proof, not a native higher-codata theorem.

[Ordered and equivariant lifting](ORDERED-AND-EQUIVARIANT.md) separates the recursively ordered relative interface from mono lifting via a 2-coskeletal square counterexample, and proves the quotient-boundary characterization of mono lifting in classical semicartesian presheaves. No native higher-codata model or new checked declaration.

[Ordered M-type preservation](ORDERED-M-TYPE-PRESERVATION.md) proves preservation of natural ordered matching sections under invertible complete branch projections via a marked pullback extension lemma and chosen relative truncation lifts. The proof uses no equivariant or mono-lifting hypothesis and no new countable choice of fillers. It covers the ordinary comparison span by finality, not the native higher-codata syntax.

[isBisim semantics](ISBISIM-SEMANTICS.md) gives a positive right-adjoint final-coalgebra interpretation of the specific higher signature, its exact ordered matching representation, ordinary M-type relative-code semantics and repaired semantic theorem. It also sharpens the scope of the unrestricted counterexample. Written proofs only; no full native soundness claim.

## Consolidated manuscript (10 December 2026)

[Higher bisimulation and indexed M-types in semicartesian cubical presheaves](MANUSCRIPT.md) consolidates the obstruction, ordered matching representation, repaired preservation theorem and relative-code interpretation. [Audit](MANUSCRIPT-AUDIT.md) records proof scope and independent finite checks. An explicit span-realization lemma shows the collapse span can also arise from an actual shifted specification. Working draft, no novelty or publication claim.

[Independent ordinary Lean development](lean/README.md): first mechanisation target, Proposition 2.1 and Example 2.2. Source and separate CI added; kernel result pending at authoring. No change to native manifest.

Independent ordinary Lean check passed at 50fa7318: [run 48383327527](https://github.com/synthetic-research/hott/actions/runs/48383327527), 15/15 axiom-free reports. See [exact verification scope and reproduction](lean/README.md).
