# Native computation and internal universe constructions

Source audit at [557dee7](https://github.com/synthetic-research/hott/tree/557dee70640f6b09b789ac81052f9a1636c05e8ba118ab66daf7314b169e9972), Narya pin 900e3a04910c3abcc1fd84d68b1f447d6572acdb and upstream fibrancy pin df1f9252820a218fca2dc90ac1dfc955e24c6689. Reopened native tests and archived results, native bootstrap, square univalence and selected upstream strong/weak universe declarations. This supplements, not replaces, the [6 December retrospective](../research/RETROSPECTIVE.md). No fresh checker execution, external soundness proof, current-head survey or proof change. The attempted pinned documentation path doc/hott.rst was unavailable; implementation claims below use the source, not a new exhaustive documentation audit.

## 1. Native HOTT: what the archived probes actually show

[native/tests/univalence.ny](../native/tests/univalence.ny) reproduces the pinned native source: is11 takes inner Id contractions of both total partner fibres; is11_Id induces the same condition on relative identity types using the higher action of the contractions and transport along their endpoint paths; bisim_of_11 recurses to supply native isBisim. univalence(A,B,f,fe) glues the relation Id B (f a) b, with right centres from based identity singleton contraction and left centres from fe.

The [archived run](../native/results.json) records seven experiments (five accepts and two expected E0401 rejections) with compiler revision 900e3a04, binary SHA256 and diagnostics. The current manifest includes ten Narya source files, including three support sources not separately executed in that historical seven-probe report. Do not equate these counts.

| Probe | Archived result | Exact scope |
| --- | --- | --- |
| native_beta | accept | Id B ((univalence A B f fe).trr a) (f a), witnessed by refl(f a) |
| native_beta_reverse | accept | Id A ((univalence A B f fe).trl b) (fe b.center.fst), by reflexivity |
| bad_beta | E0401 | unrelated b cannot replace f a in the above reflexivity proof |
| J_typal | accept | Jβ is an inner identity proof, built using a cube, not reflexivity |
| J_strict | E0401 | refl pa does not check at the generic tested J beta type |
| branch_collision, tree_collision | accept | parametric outer-equality arguments, not native universe computation; tree theorem conditional |

J_core defines Paulin–Möhring J: take sq = refl(y↦Id A a y) p, q=sq.trr.1(refl a), s=sq.liftr.1(refl a), and transport pa using refl P q (sym s).trr.1. Jβ constructs a cube to compare this transport to the original pa. Its acceptance does not supply judgemental J beta; rejection of refl does not rule out every alternative eliminator. The native univalence computation tests are generic in A,B,f,fe; they concern transport of ELEMENTS along a constructed type identification, not transport of an identification/correspondence along a square in the universe.

[lib/hott/fibrancy.ny](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/lib/hott/fibrancy.ny) contains the bootstrap isFibrant, fib_rtr, fib_pi, isbisim_rtr, pre_univalence and fib_glue. Its comment explains the eta expansion of pre_univalence in fib_glue to make a structure whose fields can be extracted for the glue computation rules. It is not a proof that the entire native universe is fibrant. The retrospective's broader implementation inventory was not independently rerun here.

## 2. Weak fibrancy and square univalence

In [univalence_ee.ny](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hct-hott.t/univalence_ee.ny#L321-L367), the input consists of four Fib vertices, four specified Fib bridges, a Fib-valued relation on their complete square boundary, and isBisim_ee of that relation. The output is Fib^(pp) A02 A12 A20 A21. Gel_ee packages the raw relation as a square; 𝕗Gel_ee transfers pointwise fibrancy along Gel_ee_iso; pre_univalence_ee uses the higher bisimulation transferred by isbisim_ee_eqv to construct the fibrancy part. The final pair is a square of fibrant types. This is a supplied-boundary construction under a square-specific higher bisimulation premise. It does not give transport of an arbitrary correspondence along an arbitrary universe square. The full internal proof was not reconstructed; the final construction and its signatures were inspected.

[univ.ny](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/univ.ny) is unfinished at this pin. inv at line 384 is a hole. fiblemma at lines 392–397 takes A and f:isFibrant A, aims at isFibrant(isFibrant A), and leaves lifts and recursive identity fibrancy unfinished. fiblemma2 at lines 411–415 asks for fibrancy of a specified bridge of fibrancy witnesses. Further attempts at lines 632 and 943 remain distinct incomplete versions. The file includes experimental axioms and other attempts, not a completed weak universe theorem. The retrospective reports a rejected checker run; no new execution here.

Our ComparisonBisimulation instead quantifies over OUTER Eqv A B and asks for a raw higher bisimulation on chosen weak-fibrancy witnesses with the particular FibrancyComparison relation. The local mutual derivability with ComparisonDiagonalLifts is a conditional result, not an equivalence of witness types. No proof identifies it with fiblemma, fiblemma2, univalence_ee or a necessary condition for native universe computation.

## 3. Strong fibrancy

[isstrongfibrant.ny](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/isstrongfibrant.ny#L11-L36) defines a higher predicate with two OUTER contractibility fields for the total partner fibres and a recursive id field. issfib_to_isfib obtains weak transports and lifts by projecting the centres, recursing on the id field. The two notions are not interchangeable.

For A:SFib, the based bridge space Singl(A,a)=Σ(b:A.t).Br(A.t,a,b) is outer contractible by the degenerate action of A.f. ssingl compares (a,rel a) to (b,p) by concatenating the paths to the centre. Projection gives sbridge_to_eq. Conversely eq.to_Br is outer path induction. sbridge_fro_to eliminates the singleton equality, and sbridge_to_fro uses path algebra. sbridge_eqv_eq establishes Br(A.t,a,b) ≅ eq(A.t,a,b). This is an internal equivalence, not judgemental equality or a claim all strongly fibrant types are sets. Under our earlier diagonal-outer-equality semantic assumption it would truncate inner identity; with outer univalence, the higher homotopy may instead reside in outer equality.

### General strong-fibrancy criterion

[sfib_universe.ny](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/sfib_universe.ny#L158-L266) supplies a mathematical construction worth distinguishing from the universe application. Given a bridge of outer contractions c2 between c0 and c1, iscontr_of_Br produces outer contraction of every prescribed relative fibre by transporting the centre back along c0.contract and c1.contract. This resembles our contr_bridge; exact proof equality not checked.

The mutually defined shape ∂ X and type T X y encode the full relative boundary: zero gives X, successor contains two earlier shapes, their bridge and two prescribed values; T at successor is the relative bridge type of these values. H_all and H_all_l induct on a bridge of shapes, starting from H₀_type and H₀l_type (outer contractibility of every based bridge space in both directions). Successor uses iscontr_of_Br on the higher action of the preceding contraction, with a symmetry retraction. 𝕤T uses these for directional fields and corecurses in id at the successor shape. Thus 𝕤X constructs strong fibrancy from the two based bridge contractions with crisp X,h₀,h₀l under the discrete coreflector. This is not a generic weak-lift successor theorem: complete outer contractions and their higher actions are stronger input. It is a useful comparison to the local boundary tower, not a proven translation.

### Universe application and its assumptions

H₀(A) contracts Σ(B:SFib).Br SFib A B with centre (A,rel A). Reassociate it into the underlying (B.t, bridge of types) and fibrancy data (B.f, bridge of fibrancies). Br_base_eq uses equivalence induction and pointwise equivalence of relations; Br_fib_prop uses uniqueness of strong fibrancy and its higher action. The reverse H₀l is dual. Apply 𝕤X to obtain 𝕤SFib; SFib_univalence follows by sbridge_eqv_eq.

[sfib_axioms.ny](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/sfib_axioms.ny) explicitly identifies four outer assumptions:
- ua_contract: the total type of outer equivalences out of A contracts to (A,id).
- Gel_η: X:Br Type A B is outer equal to Gel of its pointwise types.
- sfib_prop: any two strong fibrancy witnesses are outer equal.
- funext imported from fibrant_types.

The first supplies equivalence induction, the second and funext together with outer ua identify pointwise equivalent bridges, the third disposes of the fibrancy component. Even if the base centre is immediately available, the centre in iscontr_of_Br contains eq.trl2 applied to the lower contraction paths; those paths use the axioms in H₀ and H₀l. The retrospective identifies the resulting stuck computation when using this proof as a bootstrap without extra reduction rules. This is a source-level explanation, not an independently executed normalization test or an impossibility result for all native implementations. The construction is accepted according to the retrospective, with its stated flags; no fresh execution here. The separate sfib_univalence.ny has strong bisimulation/pre_univalence constructions; do not conflate that file with the SFib_univalence declaration in sfib_universe.ny.

## 4. Research boundary

The four relevant achievements are different: native element transport along glue, square formation from a supplied bisimulation, an internal strong universe under axioms, and conditional weak comparison constructions. None of the inspected results proves a consistent stratified, normalizing, decidable native HOTT with computational universe transport in every dimension. Conversely no local obstruction proves such a theory impossible.

The general strong criterion and explicit axiom-dependent universe proof are useful mathematical results to index on their own terms. Our comparison witness problem remains unproved necessary for the original objective. Do not initiate another speculative comparison increment on this basis. Next documentary tasks: audit the separate indexed M-type obstruction suite against bisim.ny at df1f925 (especially the crisp versus nonmodal distinction), run the complete static inventory in a checkout, and reconcile the result ledger with the retrospective.

## Provenance correction (9 December 2026)

Direct comparison with [bisim.ny, lines 839–877](https://github.com/gwaithimirdain/fibrancy/blob/df1f9252820a218fca2dc90ac1dfc955e24c6689/bisim.ny#L839-L877) identifies isFibrant_iso as the upstream counterpart of FibrancyComparisonWithBridgeEquiv instantiated with Id_eqv, isFibrant_iso_eqv as the unfinished counterpart of forward_comparison, and isBisim_isFibrant_iso as the unfinished counterpart of ComparisonBisimulation. The five fields match modulo notation, the explicit relative-equivalence parameter, and its chosen implementation. The local forward comparison completes the missing lift/path-algebra fields; its first transport clause and recursive structure follow upstream. Equality/equivalence of the predicates instantiated with distinct relative equivalence proofs has not been established. This supersedes the earlier limited-source classification of the predicate as local. The specialised supporting constructions and conditional reductions still require separate provenance and novelty audits. See [comparison and indexed M-type audit](INDEXED-M-TYPES.md).
