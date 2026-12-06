import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "backward_specs"
import "identity_comparison"

{` Transport the complete observation, and exhibit its relative path code. `}
def replace_pair_endpoints (X0 X1 : Type) (X2 : Br Type X0 X1)
  (P0 : X0 → Type) (P1 : X1 → Type)
  (P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1) (u0 v0 : Pair X0 P0)
  (u1 v1 : Pair X1 P1) (q0 : PairCode X0 P0 u0 v0)
  (q1 : PairCode X1 P1 u1 v1) (w : rel Pair X2 P2 u0 u1)
  : rel Pair X2 P2 v0 v1
  ≔ tr2 (Pair X0 P0) (Pair X1 P1) (rel Pair X2 P2) u0 v0 u1 v1
      (pair_decode X0 P0 u0 v0 (q0 .fst) (q0 .snd))
      (pair_decode X1 P1 u1 v1 (q1 .fst) (q1 .snd)) w

def replace_pair_endpoints_code_at (X0 X1 : Type) (X2 : Br Type X0 X1)
  (P0 : X0 → Type) (P1 : X1 → Type)
  (P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1) (a0 b0 : X0)
  (x0 : P0 a0) (y0 : P0 b0) (a1 b1 : X1) (x1 : P1 a1) (y1 : P1 b1)
  (p0 : eq X0 a0 b0) (q0 : eqd X0 P0 a0 b0 p0 x0 y0) (p1 : eq X1 a1 b1)
  (q1 : eqd X1 P1 a1 b1 p1 x1 y1) (w : rel Pair X2 P2 (a0, x0) (a1, x1))
  : rel PairCode X2 P2 w
      (replace_pair_endpoints X0 X1 X2 P0 P1 P2 (a0, x0) (b0, y0) (a1, x1)
         (b1, y1) (p0, q0) (p1, q1) w) (p0, q0) (p1, q1)
  ≔ match p0, q0, p1, q1 [ rfl., rfl., rfl., rfl. ↦ (rfl., rfl.) ]

def replace_pair_endpoints_code (X0 X1 : Type) (X2 : Br Type X0 X1)
  (P0 : X0 → Type) (P1 : X1 → Type)
  (P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1) (u0 v0 : Pair X0 P0)
  (u1 v1 : Pair X1 P1) (q0 : PairCode X0 P0 u0 v0)
  (q1 : PairCode X1 P1 u1 v1) (w : rel Pair X2 P2 u0 u1)
  : rel PairCode X2 P2 w
      (replace_pair_endpoints X0 X1 X2 P0 P1 P2 u0 v0 u1 v1 q0 q1 w) q0 q1
  ≔ replace_pair_endpoints_code_at X0 X1 X2 P0 P1 P2 (u0 .fst) (v0 .fst)
      (u0 .snd) (v0 .snd) (u1 .fst) (v1 .fst) (u1 .snd) (v1 .snd) (q0 .fst)
      (q0 .snd) (q1 .fst) (q1 .snd) w

{` A new first bridge, retaining all actual present methods. `}
def replace_fibrancy_endpoints (A0 A1 : Type) (A2 : Br Type A0 A1)
  (f0 : isFibrant A0) (f1 : isFibrant A1) (g0 : isFibrant A0)
  (g1 : isFibrant A1) (k0 : FibrancyComparison A0 A0 (id_eqv A0) f0 g0)
  (k1 : FibrancyComparison A1 A1 (id_eqv A1) f1 g1)
  (w : Br isFibrant A2 f0 f1)
  : Br isFibrant A2 g0 g1
  ≔ [
| .trr.1 ↦ w .trr
| .trl.1 ↦ w .trl
| .liftr.1 ↦ w .liftr
| .liftl.1 ↦ w .liftl
| .id.1 ↦ w .id
| .trr.p ⤇ b ⤇
    (replace_pair_endpoints A0.1 A1.1 A2.1 (y ↦ A0.2 b.0 y)
       (y ↦ A1.2 b.1 y) (y ⤇ sym A2.2 b.2 y)
       (f0.2 .trr b.0, f0.2 .liftr b.0) (g0.2 .trr b.0, g0.2 .liftr b.0)
       (f1.2 .trr b.1, f1.2 .liftr b.1) (g1.2 .trr b.1, g1.2 .liftr b.1)
       (k0.2 .trr b.0, k0.2 .liftr b.0) (k1.2 .trr b.1, k1.2 .liftr b.1)
       (sym w.2 .trr.1 b.2, sym w.2 .liftr.1 b.2)) .fst
| .liftr.p ⤇ b ⤇
    (replace_pair_endpoints A0.1 A1.1 A2.1 (y ↦ A0.2 b.0 y)
       (y ↦ A1.2 b.1 y) (y ⤇ sym A2.2 b.2 y)
       (f0.2 .trr b.0, f0.2 .liftr b.0) (g0.2 .trr b.0, g0.2 .liftr b.0)
       (f1.2 .trr b.1, f1.2 .liftr b.1) (g1.2 .trr b.1, g1.2 .liftr b.1)
       (k0.2 .trr b.0, k0.2 .liftr b.0) (k1.2 .trr b.1, k1.2 .liftr b.1)
       (sym w.2 .trr.1 b.2, sym w.2 .liftr.1 b.2)) .snd
| .trl.p ⤇ b ⤇
    (replace_pair_endpoints A0.0 A1.0 A2.0 (y ↦ A0.2 y b.0)
       (y ↦ A1.2 y b.1) (y ⤇ sym A2.2 y b.2)
       (f0.2 .trl b.0, f0.2 .liftl b.0) (g0.2 .trl b.0, g0.2 .liftl b.0)
       (f1.2 .trl b.1, f1.2 .liftl b.1) (g1.2 .trl b.1, g1.2 .liftl b.1)
       (k0.2 .trl b.0, k0.2 .liftl b.0) (k1.2 .trl b.1, k1.2 .liftl b.1)
       (sym w.2 .trl.1 b.2, sym w.2 .liftl.1 b.2)) .fst
| .liftl.p ⤇ b ⤇
    (replace_pair_endpoints A0.0 A1.0 A2.0 (y ↦ A0.2 y b.0)
       (y ↦ A1.2 y b.1) (y ⤇ sym A2.2 y b.2)
       (f0.2 .trl b.0, f0.2 .liftl b.0) (g0.2 .trl b.0, g0.2 .liftl b.0)
       (f1.2 .trl b.1, f1.2 .liftl b.1) (g1.2 .trl b.1, g1.2 .liftl b.1)
       (k0.2 .trl b.0, k0.2 .liftl b.0) (k1.2 .trl b.1, k1.2 .liftl b.1)
       (sym w.2 .trl.1 b.2, sym w.2 .liftl.1 b.2)) .snd
| .id.p ⤇ b0 b1 ⤇
    replace_fibrancy_endpoints (A0.2 b0.0 b1.0) (A1.2 b0.1 b1.1)
      (sym A2.2 b0.2 b1.2) (f0.2 .id b0.0 b1.0) (f1.2 .id b0.1 b1.1)
      (g0.2 .id b0.0 b1.0) (g1.2 .id b0.1 b1.1) (k0.2 .id b0.0 b1.0)
      (k1.2 .id b0.1 b1.1) (sym w.2 .id.1 b0.2 b1.2)]

{` Construct the relative identity code simultaneously, over the
chosen new bridge. No arbitrary new bridge is assumed. `}
def replace_fibrancy_endpoints_code (A0 A1 : Type) (A2 : Br Type A0 A1)
  (f0 : isFibrant A0) (f1 : isFibrant A1) (g0 : isFibrant A0)
  (g1 : isFibrant A1) (k0 : FibrancyComparison A0 A0 (id_eqv A0) f0 g0)
  (k1 : FibrancyComparison A1 A1 (id_eqv A1) f1 g1)
  (w : Br isFibrant A2 f0 f1)
  : Br FibrancyComparison A2 A2 (rel id_eqv A2) w
      (replace_fibrancy_endpoints A0 A1 A2 f0 f1 g0 g1 k0 k1 w) k0 k1
  ≔ [
| .trr.1 ↦ b ↦ rfl.
| .trl.1 ↦ b ↦ rfl.
| .liftr.1 ↦ b ↦ rfl.
| .liftl.1 ↦ b ↦ rfl.
| .id.1 ↦ b c ↦ comparison_refl (A2 b c) (w .id b c)
| .trr.p ⤇ b ⤇
    (replace_pair_endpoints_code A0.1 A1.1 A2.1 (y ↦ A0.2 b.0 y)
       (y ↦ A1.2 b.1 y) (y ⤇ sym A2.2 b.2 y)
       (f0.2 .trr b.0, f0.2 .liftr b.0) (g0.2 .trr b.0, g0.2 .liftr b.0)
       (f1.2 .trr b.1, f1.2 .liftr b.1) (g1.2 .trr b.1, g1.2 .liftr b.1)
       (k0.2 .trr b.0, k0.2 .liftr b.0) (k1.2 .trr b.1, k1.2 .liftr b.1)
       (sym w.2 .trr.1 b.2, sym w.2 .liftr.1 b.2)) .fst
| .liftr.p ⤇ b ⤇
    (replace_pair_endpoints_code A0.1 A1.1 A2.1 (y ↦ A0.2 b.0 y)
       (y ↦ A1.2 b.1 y) (y ⤇ sym A2.2 b.2 y)
       (f0.2 .trr b.0, f0.2 .liftr b.0) (g0.2 .trr b.0, g0.2 .liftr b.0)
       (f1.2 .trr b.1, f1.2 .liftr b.1) (g1.2 .trr b.1, g1.2 .liftr b.1)
       (k0.2 .trr b.0, k0.2 .liftr b.0) (k1.2 .trr b.1, k1.2 .liftr b.1)
       (sym w.2 .trr.1 b.2, sym w.2 .liftr.1 b.2)) .snd
| .trl.p ⤇ b ⤇
    (replace_pair_endpoints_code A0.0 A1.0 A2.0 (y ↦ A0.2 y b.0)
       (y ↦ A1.2 y b.1) (y ⤇ sym A2.2 y b.2)
       (f0.2 .trl b.0, f0.2 .liftl b.0) (g0.2 .trl b.0, g0.2 .liftl b.0)
       (f1.2 .trl b.1, f1.2 .liftl b.1) (g1.2 .trl b.1, g1.2 .liftl b.1)
       (k0.2 .trl b.0, k0.2 .liftl b.0) (k1.2 .trl b.1, k1.2 .liftl b.1)
       (sym w.2 .trl.1 b.2, sym w.2 .liftl.1 b.2)) .fst
| .liftl.p ⤇ b ⤇
    (replace_pair_endpoints_code A0.0 A1.0 A2.0 (y ↦ A0.2 y b.0)
       (y ↦ A1.2 y b.1) (y ⤇ sym A2.2 y b.2)
       (f0.2 .trl b.0, f0.2 .liftl b.0) (g0.2 .trl b.0, g0.2 .liftl b.0)
       (f1.2 .trl b.1, f1.2 .liftl b.1) (g1.2 .trl b.1, g1.2 .liftl b.1)
       (k0.2 .trl b.0, k0.2 .liftl b.0) (k1.2 .trl b.1, k1.2 .liftl b.1)
       (sym w.2 .trl.1 b.2, sym w.2 .liftl.1 b.2)) .snd
| .id.p ⤇ b0 b1 ⤇
    replace_fibrancy_endpoints_code (A0.2 b0.0 b1.0) (A1.2 b0.1 b1.1)
      (sym A2.2 b0.2 b1.2) (f0.2 .id b0.0 b1.0) (f1.2 .id b0.1 b1.1)
      (g0.2 .id b0.0 b1.0) (g1.2 .id b0.1 b1.1) (k0.2 .id b0.0 b1.0)
      (k1.2 .id b0.1 b1.1) (sym w.2 .id.1 b0.2 b1.2)]

{` The reverse orientation retains the specified reverse code, not
an implicitly inverted code at its endpoints. `}
def replace_pair_endpoints_reversed (X0 X1 : Type) (X2 : Br Type X0 X1)
  (P0 : X0 → Type) (P1 : X1 → Type)
  (P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1) (u0 v0 : Pair X0 P0)
  (u1 v1 : Pair X1 P1) (q0 : PairCode X0 P0 v0 u0)
  (q1 : PairCode X1 P1 v1 u1) (w : rel Pair X2 P2 u0 u1)
  : rel Pair X2 P2 v0 v1
  ≔ tr2 (Pair X0 P0) (Pair X1 P1) (rel Pair X2 P2) u0 v0 u1 v1
      (eq.inv (Pair X0 P0) v0 u0
         (pair_decode X0 P0 v0 u0 (q0 .fst) (q0 .snd)))
      (eq.inv (Pair X1 P1) v1 u1
         (pair_decode X1 P1 v1 u1 (q1 .fst) (q1 .snd))) w

def replace_pair_endpoints_reversed_code_at (X0 X1 : Type)
  (X2 : Br Type X0 X1) (P0 : X0 → Type) (P1 : X1 → Type)
  (P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1) (a0 b0 : X0)
  (x0 : P0 a0) (y0 : P0 b0) (a1 b1 : X1) (x1 : P1 a1) (y1 : P1 b1)
  (p0 : eq X0 b0 a0) (q0 : eqd X0 P0 b0 a0 p0 y0 x0) (p1 : eq X1 b1 a1)
  (q1 : eqd X1 P1 b1 a1 p1 y1 x1) (w : rel Pair X2 P2 (a0, x0) (a1, x1))
  : rel PairCode X2 P2
      (replace_pair_endpoints_reversed X0 X1 X2 P0 P1 P2 (a0, x0) (b0, y0)
         (a1, x1) (b1, y1) (p0, q0) (p1, q1) w) w (p0, q0) (p1, q1)
  ≔ match p0, q0, p1, q1 [ rfl., rfl., rfl., rfl. ↦ (rfl., rfl.) ]

def replace_pair_endpoints_reversed_code (X0 X1 : Type)
  (X2 : Br Type X0 X1) (P0 : X0 → Type) (P1 : X1 → Type)
  (P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1) (u0 v0 : Pair X0 P0)
  (u1 v1 : Pair X1 P1) (q0 : PairCode X0 P0 v0 u0)
  (q1 : PairCode X1 P1 v1 u1) (w : rel Pair X2 P2 u0 u1)
  : rel PairCode X2 P2
      (replace_pair_endpoints_reversed X0 X1 X2 P0 P1 P2 u0 v0 u1 v1 q0 q1
         w) w q0 q1
  ≔ replace_pair_endpoints_reversed_code_at X0 X1 X2 P0 P1 P2 (u0 .fst)
      (v0 .fst) (u0 .snd) (v0 .snd) (u1 .fst) (v1 .fst) (u1 .snd) (v1 .snd)
      (q0 .fst) (q0 .snd) (q1 .fst) (q1 .snd) w

def replace_fibrancy_endpoints_reversed (A0 A1 : Type) (A2 : Br Type A0 A1)
  (f0 : isFibrant A0) (f1 : isFibrant A1) (g0 : isFibrant A0)
  (g1 : isFibrant A1) (k0 : FibrancyComparison A0 A0 (id_eqv A0) g0 f0)
  (k1 : FibrancyComparison A1 A1 (id_eqv A1) g1 f1)
  (w : Br isFibrant A2 f0 f1)
  : Br isFibrant A2 g0 g1
  ≔ [
| .trr.1 ↦ w .trr
| .trl.1 ↦ w .trl
| .liftr.1 ↦ w .liftr
| .liftl.1 ↦ w .liftl
| .id.1 ↦ w .id
| .trr.p ⤇ b ⤇
    (replace_pair_endpoints_reversed A0.1 A1.1 A2.1 (y ↦ A0.2 b.0 y)
       (y ↦ A1.2 b.1 y) (y ⤇ sym A2.2 b.2 y)
       (f0.2 .trr b.0, f0.2 .liftr b.0) (g0.2 .trr b.0, g0.2 .liftr b.0)
       (f1.2 .trr b.1, f1.2 .liftr b.1) (g1.2 .trr b.1, g1.2 .liftr b.1)
       (k0.2 .trr b.0, k0.2 .liftr b.0) (k1.2 .trr b.1, k1.2 .liftr b.1)
       (sym w.2 .trr.1 b.2, sym w.2 .liftr.1 b.2)) .fst
| .liftr.p ⤇ b ⤇
    (replace_pair_endpoints_reversed A0.1 A1.1 A2.1 (y ↦ A0.2 b.0 y)
       (y ↦ A1.2 b.1 y) (y ⤇ sym A2.2 b.2 y)
       (f0.2 .trr b.0, f0.2 .liftr b.0) (g0.2 .trr b.0, g0.2 .liftr b.0)
       (f1.2 .trr b.1, f1.2 .liftr b.1) (g1.2 .trr b.1, g1.2 .liftr b.1)
       (k0.2 .trr b.0, k0.2 .liftr b.0) (k1.2 .trr b.1, k1.2 .liftr b.1)
       (sym w.2 .trr.1 b.2, sym w.2 .liftr.1 b.2)) .snd
| .trl.p ⤇ b ⤇
    (replace_pair_endpoints_reversed A0.0 A1.0 A2.0 (y ↦ A0.2 y b.0)
       (y ↦ A1.2 y b.1) (y ⤇ sym A2.2 y b.2)
       (f0.2 .trl b.0, f0.2 .liftl b.0) (g0.2 .trl b.0, g0.2 .liftl b.0)
       (f1.2 .trl b.1, f1.2 .liftl b.1) (g1.2 .trl b.1, g1.2 .liftl b.1)
       (k0.2 .trl b.0, k0.2 .liftl b.0) (k1.2 .trl b.1, k1.2 .liftl b.1)
       (sym w.2 .trl.1 b.2, sym w.2 .liftl.1 b.2)) .fst
| .liftl.p ⤇ b ⤇
    (replace_pair_endpoints_reversed A0.0 A1.0 A2.0 (y ↦ A0.2 y b.0)
       (y ↦ A1.2 y b.1) (y ⤇ sym A2.2 y b.2)
       (f0.2 .trl b.0, f0.2 .liftl b.0) (g0.2 .trl b.0, g0.2 .liftl b.0)
       (f1.2 .trl b.1, f1.2 .liftl b.1) (g1.2 .trl b.1, g1.2 .liftl b.1)
       (k0.2 .trl b.0, k0.2 .liftl b.0) (k1.2 .trl b.1, k1.2 .liftl b.1)
       (sym w.2 .trl.1 b.2, sym w.2 .liftl.1 b.2)) .snd
| .id.p ⤇ b0 b1 ⤇
    replace_fibrancy_endpoints_reversed (A0.2 b0.0 b1.0) (A1.2 b0.1 b1.1)
      (sym A2.2 b0.2 b1.2) (f0.2 .id b0.0 b1.0) (f1.2 .id b0.1 b1.1)
      (g0.2 .id b0.0 b1.0) (g1.2 .id b0.1 b1.1) (k0.2 .id b0.0 b1.0)
      (k1.2 .id b0.1 b1.1) (sym w.2 .id.1 b0.2 b1.2)]

{` Construct the relative identity code simultaneously, over the
chosen new bridge. No arbitrary new bridge is assumed. `}
def replace_fibrancy_endpoints_reversed_code (A0 A1 : Type)
  (A2 : Br Type A0 A1) (f0 : isFibrant A0) (f1 : isFibrant A1)
  (g0 : isFibrant A0) (g1 : isFibrant A1)
  (k0 : FibrancyComparison A0 A0 (id_eqv A0) g0 f0)
  (k1 : FibrancyComparison A1 A1 (id_eqv A1) g1 f1)
  (w : Br isFibrant A2 f0 f1)
  : Br FibrancyComparison A2 A2 (rel id_eqv A2)
      (replace_fibrancy_endpoints_reversed A0 A1 A2 f0 f1 g0 g1 k0 k1 w) w
      k0 k1
  ≔ [
| .trr.1 ↦ b ↦ rfl.
| .trl.1 ↦ b ↦ rfl.
| .liftr.1 ↦ b ↦ rfl.
| .liftl.1 ↦ b ↦ rfl.
| .id.1 ↦ b c ↦ comparison_refl (A2 b c) (w .id b c)
| .trr.p ⤇ b ⤇
    (replace_pair_endpoints_reversed_code A0.1 A1.1 A2.1 (y ↦ A0.2 b.0 y)
       (y ↦ A1.2 b.1 y) (y ⤇ sym A2.2 b.2 y)
       (f0.2 .trr b.0, f0.2 .liftr b.0) (g0.2 .trr b.0, g0.2 .liftr b.0)
       (f1.2 .trr b.1, f1.2 .liftr b.1) (g1.2 .trr b.1, g1.2 .liftr b.1)
       (k0.2 .trr b.0, k0.2 .liftr b.0) (k1.2 .trr b.1, k1.2 .liftr b.1)
       (sym w.2 .trr.1 b.2, sym w.2 .liftr.1 b.2)) .fst
| .liftr.p ⤇ b ⤇
    (replace_pair_endpoints_reversed_code A0.1 A1.1 A2.1 (y ↦ A0.2 b.0 y)
       (y ↦ A1.2 b.1 y) (y ⤇ sym A2.2 b.2 y)
       (f0.2 .trr b.0, f0.2 .liftr b.0) (g0.2 .trr b.0, g0.2 .liftr b.0)
       (f1.2 .trr b.1, f1.2 .liftr b.1) (g1.2 .trr b.1, g1.2 .liftr b.1)
       (k0.2 .trr b.0, k0.2 .liftr b.0) (k1.2 .trr b.1, k1.2 .liftr b.1)
       (sym w.2 .trr.1 b.2, sym w.2 .liftr.1 b.2)) .snd
| .trl.p ⤇ b ⤇
    (replace_pair_endpoints_reversed_code A0.0 A1.0 A2.0 (y ↦ A0.2 y b.0)
       (y ↦ A1.2 y b.1) (y ⤇ sym A2.2 y b.2)
       (f0.2 .trl b.0, f0.2 .liftl b.0) (g0.2 .trl b.0, g0.2 .liftl b.0)
       (f1.2 .trl b.1, f1.2 .liftl b.1) (g1.2 .trl b.1, g1.2 .liftl b.1)
       (k0.2 .trl b.0, k0.2 .liftl b.0) (k1.2 .trl b.1, k1.2 .liftl b.1)
       (sym w.2 .trl.1 b.2, sym w.2 .liftl.1 b.2)) .fst
| .liftl.p ⤇ b ⤇
    (replace_pair_endpoints_reversed_code A0.0 A1.0 A2.0 (y ↦ A0.2 y b.0)
       (y ↦ A1.2 y b.1) (y ⤇ sym A2.2 y b.2)
       (f0.2 .trl b.0, f0.2 .liftl b.0) (g0.2 .trl b.0, g0.2 .liftl b.0)
       (f1.2 .trl b.1, f1.2 .liftl b.1) (g1.2 .trl b.1, g1.2 .liftl b.1)
       (k0.2 .trl b.0, k0.2 .liftl b.0) (k1.2 .trl b.1, k1.2 .liftl b.1)
       (sym w.2 .trl.1 b.2, sym w.2 .liftl.1 b.2)) .snd
| .id.p ⤇ b0 b1 ⤇
    replace_fibrancy_endpoints_reversed_code (A0.2 b0.0 b1.0)
      (A1.2 b0.1 b1.1) (sym A2.2 b0.2 b1.2) (f0.2 .id b0.0 b1.0)
      (f1.2 .id b0.1 b1.1) (g0.2 .id b0.0 b1.0) (g1.2 .id b0.1 b1.1)
      (k0.2 .id b0.0 b1.0) (k1.2 .id b0.1 b1.1) (sym w.2 .id.1 b0.2 b1.2)]
