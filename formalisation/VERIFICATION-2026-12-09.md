# Current manifest verification and principal import closure

9 December 2026 JST. Audited head [21d046f](https://github.com/synthetic-research/hott/tree/21d046fef7c9f5984d89a29b6799a27279e8002b45ae3fb337d0a8487e97ba57). Documentation only.

## Direct CI evidence

[Run 48133010345](https://github.com/synthetic-research/hott/actions/runs/48133010345), [check job 147713940130](https://github.com/synthetic-research/hott/actions/runs/48133010345/job/147713940130). Inspected actual job log and step conclusions. The check job succeeded, both pinned release tarball and executable SHA256 checks returned OK, and the final line says 191 of 191 files as expected, Narya 900e3a04 (pinned revision). The per-file PASS lines count 10 native, 10 obstruction, 171 fibrancy. The manifest splits those into 180 expected acceptances and 11 expected rejections. PASS means the expected result, not that every source was accepted.

The pin is 900e3a04910c3abcc1fd84d68b1f447d6572acdb; executable SHA256 aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d. The verifier uses -no-reformat, -source-only, -no-write-compiled and -v with manifest flag sets; it scans for axioms/hole syntax outside comments and strings and checks diagnostic codes, exact rejection locations and expected text. The verification_check artifact ID is 16201465649 (not independently downloaded). Checked-source artifact ID 16201201940. Archived replay was not needed (verifier unchanged). These were existing CI results, not a new run launched by this session.

[Lint job 147713939397](https://github.com/synthetic-research/hott/actions/runs/48133010345/job/147713939397) failed Ruff check and format for formalisation/audit_sources.py: nonexecutable shebang, three aliases re.M, formatting. Narya layout passed. Corrected the reported Ruff violations in the documentary script; no confirmation of subsequent CI claimed.

Compared the recursive Git tree of 21d046f against original inventory baseline 23a49eb33af549a73ba7a787748f8f684e492129cce94215b0a87903d1f84174: both have 191 .ny files, and all current paths and blob IDs match the baseline. This establishes unchanged proof sources, not validity of the kernel.

## Principal import graph

Fetched 35 actual source blobs via connector at 21d046f, in four batches. Historical module list used only as retrieval seed. Lexically removed flat block comments and line comments, extracted anchored import lines, resolved relative paths, and counted anchored def lines. Reconstructed edges in [principal-imports.tsv](principal-imports.tsv). Traversal from diagonal_lifts visits 35 modules; 238 import edges, 374 lexical def occurrences, cycle encountered: false. All edges resolve within the set. Seven foundations, ten boundary, eighteen comparison files. Lexical definition count is not number of independent theorems, and reachability is not declaration-level logical necessity. Nested comments and strings are limitations of the lexical scan; CI is the stronger evidence for successful import checking. No full repository graph yet.

## Outstanding

Local environment: git ls-remote https://github.com/synthetic-research/hott.git HEAD failed with Could not resolve host: github.com; narya, opam and gh not found on PATH. Source API 24-file batch exceeded tool call limit. The full audit_sources.py invocation on a checkout was not executed. Run from checkout: python3 formalisation/audit_sources.py --ref HEAD --out /tmp/hott-audit. Inspect warnings and resolve them before calling the result complete. Independent transitive declaration assumptions (including native primitives), productivity/positivity and stratified universe metatheory remain unproved. A source scan and absence of diagnostic axioms/holes do not establish these. No research increment.

## Follow-up at daaef16

[CI run 48143221049](https://github.com/synthetic-research/hott/actions/runs/48143221049), check job 147750183371: both tarball and executable SHA256 checks OK, final log again 191 of 191 files as expected, Narya 900e3a04. Lint job 147750182916: Ruff check passed, Ruff format failed; its exact diff requests a blank line after the module docstring and double quotes around DECL, KEYWORD and BLOCK regex literals. Applied that diff in this update; subsequent CI not yet inspected. No independent local execution. The complete 191-module lexical inventory remains outstanding.

## Green CI at 51cbbc2

[Run 48260413094](https://github.com/synthetic-research/hott/actions/runs/48260413094), lint job 148152569561 and check job 148152569867 both succeeded. Inspected the latter log: pinned release tarball and executable SHA256 checks OK; final line 191 of 191 files as expected, Narya 900e3a04. The previous Ruff format failure is resolved. This is existing exact-head CI evidence, not a newly launched local execution. No claim of a complete repository-wide static graph or soundness. This refers to 51cbbc2, not the new documentary commit.
