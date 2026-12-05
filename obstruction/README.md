# Computational HoTT — Verification checkpoint VI

See TECHNICAL-NOTE.md for the consolidated technical argument and bibliography. This directory is independent of prior checkpoint ZIPs and contains all imported source files. results.json is the archived checkpoint VI report. The directory does not run on its own: run.py calls ../verify.py, which writes a new report to ../verification_run.json. The compiler is not bundled.

Pinned compiler: Narya revision 900e3a04, build dated 2026-12-03, from https://github.com/gwaithimirdain/narya/actions/runs/47229636239. SHA-256: `aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d`. The previous downloaded Pages artifact contains artifact.tar, which contains releases/narya-master-static.tar.gz. Extract that distribution and, from the repository root, run `python3 verify.py /absolute/path/to/narya --suite obstruction` (`python3 obstruction/run.py /absolute/path/to/narya` is equivalent).

New file: tests/repair.ny. `sufficientSelected` checks non-indexed strict-label lifting under outer uniqueness and selected branch witnesses; `necessary` is the other implication. `reverseBisim`, `forward_right`, `forward_inverse` and `forward_total` strengthen the exact indexed theorem's collapse to require only ForwardClaim. In the current run, six positive files passed and the negative conversion probe failed as intended. The complete prior indexed and modal proofs are also rerun. The initial failed direct dependent match was replaced by an explicit outer transport (cast_source).

Limitations: modal crisp refutations are not a nonmodal negation. Productivity, stratification and soundness are not certified by this compiler. The literature search is preliminary. No repo edits and no Agda execution.
