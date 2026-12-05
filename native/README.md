# Native HOTT computation — checkpoint III

Pinned Narya revision: 900e3a04910c3abcc1fd84d68b1f447d6572acdb. See the root README for executable provenance.

Five accepted probes: generic forward and backward univalence computation by reflexivity, the upstream typal J beta proof, branch collision, and conditional tree collision. Two intended E0401 conversion rejections: false generic univalence and strict generic J beta for the tested eliminator. These are not a proof of impossibility of another J construction.

The original execution report is results.json. Some inherited comments in the source describe the earlier unexecuted checkpoint; the saved report supersedes those comments. The native univalence source is the exact upstream file at test/black/hott.t/univalence.ny, Git blob a68d84a798abf8af02cb0293c75e7966858a3d8e. J_core and J_typal extract the relevant declarations from upstream J.ny (blob 85953f8584f21496443bcdd56338d50ca93821b6). The outer equality fragment is adapted from pinned fibrancy/bookhott.ny. See root README for links and limitations.

From the repository root, `python3 verify.py replay /path/to/narya --suite native` replays the archived run, and `python3 verify.py check /path/to/narya --suite native` checks the current sources.
