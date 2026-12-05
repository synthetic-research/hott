# Cubical Agda baseline — not yet executed

The three files are candidate probes from checkpoints I–II. Use Agda 2.8.0 and a clean checkout of agda/cubical at 23fc07ba1939a2782d256e2aa6f6f04d414ea0d8. Upstream CI run 47417226582 succeeded, but did not execute these probes; it had no downloadable compiler artifact.

From this directory, for each module in order, use:

    agda --no-libraries --safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch -WShadowingInTelescope --guardedness -i . -i /absolute/path/to/cubical Benchmark.agda

Replace the last argument with StrictGeneric.agda and StrictClosed.agda for the separate conversion probes. Record actual diagnostics; neither strict result is assumed. A failure of conversion must be distinguished from a missing import, syntax or resource failure. The generic typal law in upstream Cubical/Foundations/Univalence.agda is uaβ; its existence alone does not settle the generic or closed judgmental probe.

The Narya comparison has actual executions in ../native/results.json. Do not treat the unexecuted Agda candidates as a negative result.
