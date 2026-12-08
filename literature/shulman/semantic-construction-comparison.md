# Two semantic construction patterns

Reading synthesis, 8 December 2026. See [dTT](displayed-type-theory.md), [strict univalent universes](strict-univalent-universes-2019.md), [right adjoint](amazing-right-adjoint.md), and [higher codata](higher-codata.md). These are related methods, not interchangeable theorems.

| Pattern | Input | Required compatibility | Output |
| --- | --- | --- | --- |
| dTT copointed coalgebra | Display polynomial | Fibrational gap maps and limit preservation | Terminal coalgebra with corecursor |
| Right-adjoint classifier | Family over extended context | Global/slice adjunction and size conditions | Classification of structured families |
| Strict univalent universe | Fibred structure on a model category | Local representability, relative acyclicity, homotopy invariance, size bounds | Fibrant univalent classifier; further semantic coherence |
| Local comparison development | Higher codata and selected outer comparisons | Uniform specialised comparison lifts | Conditional comparison bisimulation |

The first three have separate source-specific hypotheses. The fourth is the local open problem in the previous research, not a consequence or negation of the other rows.

For the formalisation inventory, add provenance tags for source-faithful definitions, local adaptations, local derived results, model-level results and unverified interpretations. A finite approximation must record its actual restriction maps; classification must specify what is classified; an extension lemma must specify what data are retained; a computational claim must specify the reduction rule and checker or proof of metatheory. This is an audit criterion, not a new construction proposal.

The next priority is the explicit proof architecture of injective fibrations and Shulman's earlier inverse-diagram work, not another reformulation of the local open obligation.
