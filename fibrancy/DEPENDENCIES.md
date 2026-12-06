# Source dependency audit

The principal entry point is [comparison/diagonal_lifts.ny](comparison/diagonal_lifts.ny).
The source import graph was audited before migration at
[2abd92e](https://github.com/synthetic-research/hott/tree/2abd92e6550c147ed1bf07247a7264bb82a7a0163b75d6358b93aa8e848e471e).
All 75 original source files are retained, and only import path strings change.
Module names here are the current ones; the audit itself used the names of its time.
The closure includes the entry point. The following is syntactic reachability,
not a claim of minimal logical dependencies or a restriction on future proof
development.

The 35 reachable modules (relative to fibrancy/) are:

| Subject | Modules |
| --- | --- |
| foundations | bridge_equivalence, contraction, dependent_equality, fibrancy_transfer, inner_contraction, inverse, outer_fragment |
| boundary | boundary_rep, boundary_tower, closed_lift_presentation, compatible_sections, hereditary_assembly, hereditary_inhabitance, hereditary_presentation, hereditary_retract, uniform_selection, weak_compatible_sections |
| comparison | backward, backward_specs, backward_transfer, comparison_tower, diagonal_lifts, direct_backward, direct_forward, eta_assembly, forward, forward_specs, hereditary_criterion, inner_criterion, lift_alignment, local_boundary, observations, outer_criterion, selections, tower_lifts |

Eight of these were introduced in PR #3: uniform_selection, boundary_tower,
boundary_rep, hereditary_presentation, comparison_tower, closed_lift_presentation,
tower_lifts and diagonal_lifts. The earlier observation families, fresh
geometry, backward alignment and dependent decomposition remain available.
The actual graph may change when the missing lifts are constructed.

To regenerate the closure from the current source tree (from fibrancy/):

    python3 - <<'PY'
    from pathlib import Path
    import re

    root = Path.cwd()
    seen = set()

    def visit(path):
        path = path.resolve()
        if path in seen:
            return
        seen.add(path)
        for name in re.findall(r'^import "([^"]+)"', path.read_text(), re.M):
            visit(path.parent / (name + ".ny"))

    visit(root / "comparison/diagonal_lifts.ny")
    for path in sorted(seen):
        print(path.relative_to(root))
    print("Total:", len(seen))
    PY

This is an audit of the present import syntax, not a second proof checker.
Narya and the manifest-based verifier remain the authority for checking the
actual sources.
