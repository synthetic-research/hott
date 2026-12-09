# Manuscript audit — 10 December 2026

Scope: consolidate the preceding written proofs in [MANUSCRIPT.md](MANUSCRIPT.md), not develop a new foundation or claim independent refereeing. The owner requested this follow-up after the signature-level theorem. Stop with a single inspectable manuscript and evidence ledger.

## Proof audit

- Proposition 2.1: preserves the inhabitance qualification and does not claim an equivalence of witness types. The finite-word proof uses ordinary lists and identity elimination only; finality claims are confined to extensional semantics.
- Example 2.2: separate the two branch witness values from their identical endpoints. Both ordinary label bijections hold. No assertion of raw higher branch structure for this Set example.
- Lemma 3.1: marked pullback domains, not arbitrary monomorphisms or cartesian products of representables. The no-reuse rule is needed in the surviving-variable substitution case.
- Lemma 3.2: new explicit realization check. The original upstream proposal already takes arbitrary correspondences; this lemma additionally ensures that the collapse example can occur as the span of an actual shifted specification. It does not prove uniqueness of shifted codes. The proof uses the constant/variable restriction cases of POTT.
- Theorem 4.1: distinguish the smallness of fibres from size of the span classifier; use an explicit inaccessible bound and larger ambient universe. The full P G coordinate must be included in the relative fibre definition. The order of iteration is first mark then subsequent marks; precomposition inserts new marks after those already selected. The dependent right adjoint is external. The model does not supply full native comatch typing or conversion.
- Proposition 5.1: finite check independently reimplemented the low-dimensional presheaf and ordered matching choices (see below). The all-dimensional argument still requires the coskeleton universal property.
- Theorem 6.1: branch isomorphisms hold over all complete label witnesses, not only selected labels. The marked child domain has successor index, not root index. The comparison identification uses both invertible projections and side finality; it is not the actual-relative-code theorem of §7. No claim of necessity of the branch premise.
- §7: actual shifted specifications, fixed endpoint trees, compatible truncations. Uses the dependent-function decomposition, not an assumption that shift preserves arbitrary dependent products. Extensional equality in the model is not a native identity proof.
- §8: collapse span has an H-term by the representation theorem and the vertex assignment calculation. No statement of syntactic nonderivability for all Narya.

## Finite executable evidence

An independently written disposable Python script (/tmp/check_ordered.py in this session) enumerated the semicartesian substitution category in dimensions 0–2, with constants -2,-1 and nonnegative variable indices. It represented cells by dictionaries of edge values and square orders on canonical face maps. It used composition by substitution, restricted edge values (constant edges degenerate), restricted square orders (degenerate when fewer than two variables survive; otherwise permuted), and constructed marked fillers by the boundary rule in the manuscript.

Observed output:
```
truncated composition tests 13304 cell counts [1, 2, 29]
one-marked-axis naturality tests 21905
two-marked-axis naturality tests 987
all-e boundary: 2 fillers, fixed: 0
```

The first check exhausts every truncated cell and composable pair of substitutions between dimensions 0–2. The second exhausts all endpoint pairs at unmarked parameter dimensions 0–2 and substitutions with source dimension 0–2. The third tests all square inputs at parameter dimension 0 and 100 pseudorandom three-dimensional input cubes (seed 20261210) at parameter dimension 1, with substitutions from parameter dimensions 0–2. Both naturality checks verify the boundary equation on the input problem. This is corroboration, not a mechanization of the coskeleton proof or of any general categorical result. A local standalone script is not part of the native manifest. No Lean, Agda, Coq, Narya or Ruff executable was found on PATH. No new native source was written or independently checked.

## Primary sources reopened

- Pinned upstream bisim.ny 540–715 (native encode/decode and extensionality) and 716–836 (arbitrary correspondence, selected target transport, incomplete comparison proof); local hereditary.ny; pinned higher-types.rst and codata-types.rst. The native source is unfinished, not a published theorem.
- Altenkirch et al., author repository PDF [here](https://nottingham-repository.worktribe.com/OutputFile/39991021), Problems 3.5 and 3.7, including the actual case analysis for mk∀Π. Text inspected; screenshot attempts failed. The manuscript gives its own marked-pullback and span-realization argument.
- Tanaka, [TYPES 2024 proceedings HTML](https://drops.dagstuhl.de/storage/00lipics/lipics-vol336-types2024/html/LIPIcs.TYPES.2024.8/LIPIcs.TYPES.2024.8.html), Thm 38 explicitly uses a terminal sequence and preservation of effective Kan complexes. This is adjacent work rather than evidence for originality.
- Awodey et al. [publisher record](https://doi.org/10.1016/j.aim.2026.110965), equivariance context. No new model theorem audit. Van den Berg/de Marchi citations are retained from earlier reading notes, not newly full-text audited.

## Status

Working manuscript completed, not independently refereed or mechanically verified. No authorship or submission decision made. The recommended independent checks are the dependent right-adjoint classifier/representation proof, the finite relative-code comparison (especially parameter reindexing), and the indexed projection naturality argument, followed by a mechanization in a consistent stratified setting and a targeted novelty review. No native source changes or research restart.