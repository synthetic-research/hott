import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/dependent_equality"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../foundations/inverse"
import "../boundary/hereditary_inhabitance"
import "../boundary/closed_lift_presentation"
import "backward_transfer"
import "forward"
import "backward"
import "inner_criterion"

{` The forward centre is a section respecting the actual child
transition, on an arbitrary mathematical state bridge. `}
def forward_centre_child_law (s0 s1 : ForwardState)
  (q : Br ForwardState s0 s1) (b0 : s0 .B) (b1 : s1 .B)
  : eq (ForwardFibre (forward_child_state s0 s1 q b0 b1))
      (forward_child_at s0 s1 q (forward_centre s0) (forward_centre s1)
         (rel forward_centre q) b0 b1)
      (forward_centre (forward_child_state s0 s1 q b0 b1))
  ≔ rfl.

{` The comparison at a changed first witness is the same total
dependent pair along the supplied path. This is ordinary path
induction, not extensionality of native comparison codes. `}
def backward_centre_pair_at (s : BackwardState) (Af : isFibrant (s .A))
  (p : eq (isFibrant (s .A))
         (backward_transfer (s .A) (s .B) (s .e) (s .Bf)) Af)
  : eq (BackwardFibre s) (backward_centre s)
      (Af, backward_comparison_at (s .A) (s .B) (s .e) (s .Bf) Af p)
  ≔ match p [ rfl. ↦ rfl. ]

{` The backward comparison's child uses the actual path of
inverse-image selections from backward_comparison_at. Do not
assume the selected and required first witnesses convertible. `}
def backward_centre_child_law (s0 s1 : BackwardState)
  (q : Br BackwardState s0 s1) (b0 : s0 .B) (b1 : s1 .B)
  : let r : BackwardBoundary ≔ (
      s0 ≔ s0,
      s1 ≔ s1,
      s2 ≔ q,
      z0 ≔ backward_centre s0,
      z1 ≔ backward_centre s1) in
    let s ≔ backward_child r (b0, b1) in
    let w ≔ rel backward_centre q in
    eq (BackwardFibre s)
      (w .fst .id (s0 .e .fro b0) (s1 .e .fro b1), w .snd .id b0 b1)
      (backward_centre s)
  ≔
  let r : BackwardBoundary ≔ (
    s0 ≔ s0,
    s1 ≔ s1,
    s2 ≔ q,
    z0 ≔ backward_centre s0,
    z1 ≔ backward_centre s1) in
  let s ≔ backward_child r (b0, b1) in
  let a0 ≔ s0 .e .fro b0 in
  let a1 ≔ s1 .e .fro b1 in
  let X ≔ q .A a0 a1 in
  let D ≔ isFibrant X in
  let F0 ≔ Fibre (s0 .B) (s0 .A) (s0 .e .fro) a0 in
  let F1 ≔ Fibre (s1 .B) (s1 .A) (s1 .e .fro) a1 in
  let H : F0 → F1 → D
    ≔ z0 z1 ↦
      backward_transfer X (q .B (z0 .fst) (z1 .fst))
        (bridge_equiv_at (s0 .A) (s1 .A) (s0 .B) (s1 .B) (q .A) (q .B)
           (s0 .e) (s1 .e) (q .e) a0 a1 (z0 .fst) (z1 .fst) (z0 .snd)
           (z1 .snd)) (q .Bf .id (z0 .fst) (z1 .fst)) in
  let c0
    ≔ eqv_fibre (s0 .B) (s0 .A) (inverse_eqv (s0 .A) (s0 .B) (s0 .e)) a0 in
  let c1
    ≔ eqv_fibre (s1 .B) (s1 .A) (inverse_eqv (s1 .A) (s1 .B) (s1 .e)) a1 in
  let z0 : F0 ≔ (b0, rfl.) in
  let z1 : F1 ≔ (b1, rfl.) in
  let p
    ≔ ap_two F0 F1 D H z0 (c0 .centre) z1 (c1 .centre) (c0 .contract z0)
        (c1 .contract z1) in
  let w ≔ rel backward_centre q in
  eq.inv (BackwardFibre s) (backward_centre s)
    (w .fst .id a0 a1, w .snd .id b0 b1)
    (backward_centre_pair_at s (H (c0 .centre) (c1 .centre)) p)

{` The fixed-signature interpreter's recursive clause carries
the complete representation equivalence to the child. Test on
arbitrary higher parameters, not just the identity representation. `}
def presented_over_child_law (S0 S1 : Type) (S2 : Br Type S0 S1)
  (T0 : S0 → Type) (T1 : S1 → Type)
  (T2 : Br ((Z ↦ Z → Type) : Type → Type) S2 T0 T1)
  (m0 : ClosedLiftPresentation S0 T0) (m1 : ClosedLiftPresentation S1 T1)
  (m2 : Br ClosedLiftPresentation S2 T2 m0 m1) (s0 : S0) (s1 : S1)
  (s2 : S2 s0 s1) (X0 X1 : Type) (X2 : Br Type X0 X1) (e0 : Eqv (T0 s0) X0)
  (e1 : Eqv (T1 s1) X1) (e2 : Br Eqv (T2 s2) X2 e0 e1) (a : X0) (b : X1)
  : let u ≔ e0 .fro a in
    let v ≔ e1 .fro b in
    let k ≔ m2 .next s0 s1 s2 u v in
    let E
      ≔ compose_eqv (T0 (k .fst)) (T2 s2 u v) (X2 a b) (k .snd)
          (bridge_equiv (T0 s0) (T1 s1) (T2 s2) X0 X1 X2 e0 e1 e2 a b) in
    eq (isFibrant (X2 a b))
      ((rel fibrant_presented_over S2 T2 m2 s2 X2 e2) .id a b)
      (fibrant_presented_over S0 T0 m0 (k .fst) (X2 a b) E)
  ≔ rfl.
