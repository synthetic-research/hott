# Higher codata and fibrancy: syntax and source comparison

Reading on 8 December 2026. Sources: Narya documentation [higher types](https://narya.readthedocs.io/en/latest/higher-types.html), [HOTT](https://narya.readthedocs.io/en/latest/hott.html), [modal discreteness](https://narya.readthedocs.io/en/latest/discrete.html) (live docs, not identified with the pinned revision); Shulman [April 2026 slides](https://home.sandiego.edu/~shulman/papers/chapman-spring2026.pdf), PDF pp. 33–41, screenshots pp. 33–34 inspected; pinned upstream sources at 900e3a04910c3abcc1fd84d68b1f447d6572acdb, [isfibrant.ny](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hct-hott.t/isfibrant.ny), [hott_bookhott.ny](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hct-hott.t/hott_bookhott.ny), [fibrant_types.ny](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hct-hott.t/fibrant_types.ny), relevant declarations inspected directly. This is a reconstruction of documented rules and examples, not a full calculus, positivity/productivity proof, or fresh execution.

## 1. Three distinctions

Ordinary codata projects from ordinary elements. Higher-input codata projects from higher-dimensional elements; displayed codata may return higher-dimensional elements. The latter two may be combined but are not synonyms. Ordinary corecursion in a dimension-indexed tower is not automatically a higher-codata definition.

The documentation's fixed-type example has one field root of dimension 1, returning natural numbers. Its eliminator consumes a bridge between inhabitants of the codata, not an inhabitant at dimension zero. At dimension n, a field declared at dimension k has n!/(n-k)! oriented instances for n≥k; for n<k it has no ordinary projection. The instances arise by symmetry of the input, with a chosen canonical projection for implementation. This is a reconstruction of the counting pattern (the docs give k=1,2), not a general formal typing theorem.

Higher field types and comatch clauses are checked in the dimension-extended context. For a parameter A:Type, this means A.0, A.1 and A.2:Br Type A.0 A.1, not an unchanged A. Therefore the fixed-type right-adjoint example does not immediately yield an unrestricted internal function Type→Type. With an appropriate discrete modality, A is exempt from dimension extension; the docs give such an annotated definition. See [adjoint and classifier](amazing-right-adjoint.md) for the external categorical operation. This does not prove that every proposed internal adjunction has the desired unit, counit or naturality.

## 2. Fibrancy is a higher predicate, not pointwise data

The pinned isFibrant declaration has five dimension-one fields. Given A2:Br Type A0 A1 and phi2:Br isFibrant A2 phi0 phi1, its projections have types (notation abbreviated):

    trr : A0 → A1
    trl : A1 → A0
    liftr : (a:A0) → A2 a (trr a)
    liftl : (b:A1) → A2 (trl b) b
    id : (a:A0)(b:A1) → isFibrant (A2 a b)

Thus transport is conditional on a bridge of fibrancy witnesses. Neither isolated witnesses phi0,phi1 nor an arbitrary relation A2 suffice to provide it. A family F:X→Fib already contains a parametrically coherent assignment; applying rel F to p:Br X x y produces a bridge of fibrant types. Projecting .f.trr yields transport from F x .t to F y .t. The source's transport declaration is precisely this construction. The fifth field closes relative bridge fibres under fibrancy, with arbitrary given endpoints, not just endpoints selected by trr or trl.

The pinned source Id𝕗 and Idd𝕗 assemble fibrant homogeneous and heterogeneous identity types. concat uses transport in the family Id𝕗 A x; inverse uses transport in the family z↦Id𝕗 A z x. J transports the given motive inhabitant along the transposed lift of reflexivity; Jβ uses a cube of squares, then a relative identity field, to obtain an inner bridge from the original case to the eliminated reflexive case. Jβ is typal. No outer equality between those terms is asserted.

## 3. Example: dependent function types

For a bridge between fibrant dependent function types, transporting a function f0 forward uses backward transport of the input a1, applies f0, then transports the output over the backward-lift witness. In the nondependent case this is g(a1)=trr_B(f0(trl_A(a1))). The pinned fibrant_types.ny gives this operation in 𝕗Π. The lifts use higher squares, symmetry and recursively fibrant relative fibres. Its id clause recurses over the three input variables a0,a1,a2 and the corresponding output fibre, then transfers along id_Π_iso. Product and Sigma clauses likewise transfer from an observationally computed representation to the actual bridge type. The file explicitly says the W-type treatment uses outer function extensionality; not every result is axiom-free. These are internal definitions, not a proof of metatheoretic productivity or of native conversion for arbitrary inductive types.

## 4. Local formalisation provenance

At repository snapshot 558eae23e20173406dd257808d474e5c24ed8afb131a4fb579a23404ffb8b2bf:

| Local source/declaration | Upstream counterpart | Assessment |
| --- | --- | --- |
| [fibrancy_transfer.ny](../../fibrancy/foundations/fibrancy_transfer.ny): isFibrant | isfibrant.ny: isFibrant | Same five-field signature, modulo identifiers |
| BridgeEquivInterface, bridge_equiv_interface | hott_bookhott.ny: Id_eqv | Interface explicitly names upstream signature; local bridge_equiv proof not compared line by line |
| forward_transfer | hott_bookhott.ny: 𝕗eqv | Same transport/lift pattern and recursive relative equivalence; local outer fragment and naming differ |
| FibrancyComparisonWithBridgeEquiv, forward_comparison | [isFibrant_iso and isFibrant_iso_eqv](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L839-L868) (later audit) | Parameterised adaptation and completion of unfinished upstream construction; no equality of alternative relative-equivalence implementations asserted |
| [closed_lift_presentation.ny](../../fibrancy/boundary/closed_lift_presentation.ny): ClosedLiftPresentation, fibrant_presented_over | General higher-codata mechanism | Local conditional interpreter using full next-fibre equivalence, not construction of the classifier |

The last interpreter's recursion occurs in the higher id field with represented state and equivalence; it is not ordinary codata or an external limit by itself. The two one-sided operations supply chosen lifts. The next field must represent the entire relative fibre for arbitrary endpoints. Source declarations of presented_right_law and presented_left_law use rfl in the local outer fragment; the old verification records are evidence, not fresh checks.

The local forward_transfer supplies a fibrancy witness after outer equivalence. This is distinct from exhibiting a bridge of fibrancy witnesses over a raw relation. A pointwise outer equality of selected transport results does not by itself yield all higher comparison structure. The pinned source and the local signature do not establish that the diagonal-lift problem is necessary for native universe computation.

## 5. Native versus internal

The live HOTT docs distinguish native Type's four built-in higher transport/lift fields and glue's recursive bisimulation input from the five-field internal isFibrant predicate. Native glue uses the supplied bisimulation to compute transport. Internal type-former fibrancy proofs guide native implementation, but a separate translation and its correctness are not established by the source snippets. The docs note incomplete native computation for the universe and indexed inductives; the April 2026 talk is a dated report. The remaining task is to study the exact strong and weak upstream universe constructions and the semantic classifier, not to start another local filler attempt.

Displayed codata, as in the dTT semi-simplicial type example, deserves its own reading record. The [published paper](https://doi.org/10.1017/S096012952510025X) was identified, but the full text could not be retrieved in this session; no theorem from it is claimed here.


Provenance update, 9 December 2026: see [indexed M-type and comparison audit](../../formalisation/INDEXED-M-TYPES.md). The target comparison bisimulation itself is already formulated upstream as isBisim_isFibrant_iso. Earlier limited-source provenance is superseded; necessity for native computation remains unproved.
