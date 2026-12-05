# Source dependency audit

The principal entry point is [comparison/diagonal_lifts.ny](comparison/diagonal_lifts.ny).
The source import graph was audited before migration at
[2abd92e](https://github.com/synthetic-research/hott/tree/2abd92e6550c147ed1bf07247a7264bb82a7a0163b75d6358b93aa8e848e471e).
All 75 original source files are retained, and only import path strings change.
The closure includes the entry point. The following is syntactic reachability,
not a claim of minimal logical dependencies or a restriction on future proof
development.

The 35 reachable modules (relative to fibrancy/) are:

| Subject | Modules |
| --- | --- |
| foundations | bridge_iso, contraction, inner_contract, inverse, local, outer_fragment, transfer |
| boundary | boundary_rep, boundary_tower, closed_lift_presentation, generic_local, retract_total, total_assembly, total_presentation, uniform_local, uniform_selection, weak_local |
| comparison | back_transfer, backward_step, comparison_tower, diagonal_lifts, direct_back, direct_bridge, eta_assembly, fibre_step, inner_criterion, local_boundary, long_spec, observations, outer_criterion, reverse, reverse_obs, selections, total_criterion, tower_lifts |

Eight of these were introduced in PR #3: uniform_selection, boundary_tower,
boundary_rep, total_presentation, comparison_tower, closed_lift_presentation,
tower_lifts and diagonal_lifts. The earlier projected successor, fresh
geometry, reverse alignment and dependent decomposition remain available.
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
