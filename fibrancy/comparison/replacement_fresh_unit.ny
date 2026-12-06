import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "backward_specs"
import "identity_comparison"
import "comparison_observations"
import "self_cancellation"
import "fibrancy_endpoint_replacement"
import "endpoint_replacement"
import "forward"
import "backward"

{` A self-replacement on a complete local pair is the identity when its two
endpoint cancellation codes have been proved reflexive as PAIRS.
This uses no extensionality and no equality of codata. `}
def replace_pair_self (X0 X1 : Type) (X2 : Br Type X0 X1) (P0 : X0 → Type)
  (P1 : X1 → Type) (P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1)
  (u0 : Pair X0 P0) (u1 : Pair X1 P1) (k0 : PairCode X0 P0 u0 u0)
  (k1 : PairCode X1 P1 u1 u1)
  (h0 : eq (PairCode X0 P0 u0 u0) k0 (rfl., rfl.))
  (h1 : eq (PairCode X1 P1 u1 u1) k1 (rfl., rfl.))
  (w : rel Pair X2 P2 u0 u1)
  : eq (rel Pair X2 P2 u0 u1)
      (replace_pair_endpoints X0 X1 X2 P0 P1 P2 u0 u0 u1 u1 k0 k1 w) w
  ≔
  let K0 ≔ PairCode X0 P0 u0 u0 in
  let K1 ≔ PairCode X1 P1 u1 u1 in
  let Z ≔ rel Pair X2 P2 u0 u1 in
  let i0 : K0 ≔ (rfl., rfl.) in
  let i1 : K1 ≔ (rfl., rfl.) in
  let F : K0 → K1 → Z
    ≔ a b ↦ replace_pair_endpoints X0 X1 X2 P0 P1 P2 u0 u0 u1 u1 a b w in
  eq.cat Z (F k0 k1) (F i0 k1) w (outer.ap K0 Z (a ↦ F a k1) k0 i0 h0)
    (outer.ap K1 Z (F i0) k1 i1 h1)

def replace_pair_self_reversed (X0 X1 : Type) (X2 : Br Type X0 X1)
  (P0 : X0 → Type) (P1 : X1 → Type)
  (P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1) (u0 : Pair X0 P0)
  (u1 : Pair X1 P1) (k0 : PairCode X0 P0 u0 u0) (k1 : PairCode X1 P1 u1 u1)
  (h0 : eq (PairCode X0 P0 u0 u0) k0 (rfl., rfl.))
  (h1 : eq (PairCode X1 P1 u1 u1) k1 (rfl., rfl.))
  (w : rel Pair X2 P2 u0 u1)
  : eq (rel Pair X2 P2 u0 u1)
      (replace_pair_endpoints_reversed X0 X1 X2 P0 P1 P2 u0 u0 u1 u1 k0 k1
         w) w
  ≔
  let K0 ≔ PairCode X0 P0 u0 u0 in
  let K1 ≔ PairCode X1 P1 u1 u1 in
  let Z ≔ rel Pair X2 P2 u0 u1 in
  let i0 : K0 ≔ (rfl., rfl.) in
  let i1 : K1 ≔ (rfl., rfl.) in
  let F : K0 → K1 → Z
    ≔ a b ↦
      replace_pair_endpoints_reversed X0 X1 X2 P0 P1 P2 u0 u0 u1 u1 a b w
    in
  eq.cat Z (F k0 k1) (F i0 k1) w (outer.ap K0 Z (a ↦ F a k1) k0 i0 h0)
    (outer.ap K1 Z (F i0) k1 i1 h1)

{` The following probes use the actual higher action of the existing
self-replacement first component, with an arbitrary nondegenerate
bridge q of boundary data and arbitrary related witnesses w.
The fresh direction becomes direction one after sym. The right
and left complete local pairs are compared, not merely transports. `}
def forward_fresh_right_self_unit (r0 r1 : ForwardBoundary)
  (q : Br ForwardBoundary r0 r1) (w0 : ForwardBoundaryFibre r0)
  (w1 : ForwardBoundaryFibre r1) (w : Br ForwardBoundaryFibre q w0 w1)
  (b0 : r0 .s0 .B) (b1 : r0 .s1 .B) (b2 : r0 .s2 .B b0 b1)
  : let X0 ≔ r1 .s0 .B in
    let X1 ≔ r1 .s1 .B in
    let X2 ≔ r1 .s2 .B in
    let P0 : X0 → Type ≔ y ↦ q .s0 .B b0 y in
    let P1 : X1 → Type ≔ y ↦ q .s1 .B b1 y in
    let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
      ≔ y ⤇ sym (q .s2 .B) b2 y in
    let u0 : Pair X0 P0 ≔ (q .z0 .fst .trr b0, q .z0 .fst .liftr b0) in
    let u1 : Pair X1 P1 ≔ (q .z1 .fst .trr b1, q .z1 .fst .liftr b1) in
    let v ≔ sym (rel forward_replace_first q w (q .z0) (q .z1)) in
    let z ≔ sym (w .fst) in
    eq (rel Pair X2 P2 u0 u1) (v .trr.1 b2, v .liftr.1 b2)
      (z .trr.1 b2, z .liftr.1 b2)
  ≔
  let X0 ≔ r1 .s0 .B in
  let X1 ≔ r1 .s1 .B in
  let X2 ≔ r1 .s2 .B in
  let P0 : X0 → Type ≔ y ↦ q .s0 .B b0 y in
  let P1 : X1 → Type ≔ y ↦ q .s1 .B b1 y in
  let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
    ≔ y ⤇ sym (q .s2 .B) b2 y in
  let u0 : Pair X0 P0 ≔ (q .z0 .fst .trr b0, q .z0 .fst .liftr b0) in
  let u1 : Pair X1 P1 ≔ (q .z1 .fst .trr b1, q .z1 .fst .liftr b1) in
  let k0 ≔ rel forward_cancel_at (q .s0) (q .z0) (q .z0) in
  let k1 ≔ rel forward_cancel_at (q .s1) (q .z1) (q .z1) in
  let h0
    ≔ rel common_source_self_obs (q .s0 .A) (q .s0 .B) (q .s0 .e)
        (q .s0 .Af) (q .z0 .fst) (q .z0 .snd) in
  let h1
    ≔ rel common_source_self_obs (q .s1 .A) (q .s1 .B) (q .s1 .e)
        (q .s1 .Af) (q .z1 .fst) (q .z1 .snd) in
  let z ≔ sym (w .fst) in
  replace_pair_self X0 X1 X2 P0 P1 P2 u0 u1 (k0 .trr b0, k0 .liftr b0)
    (k1 .trr b1, k1 .liftr b1) (h0 .right b0) (h1 .right b1)
    (z .trr.1 b2, z .liftr.1 b2)

def forward_fresh_left_self_unit (r0 r1 : ForwardBoundary)
  (q : Br ForwardBoundary r0 r1) (w0 : ForwardBoundaryFibre r0)
  (w1 : ForwardBoundaryFibre r1) (w : Br ForwardBoundaryFibre q w0 w1)
  (b0 : r1 .s0 .B) (b1 : r1 .s1 .B) (b2 : r1 .s2 .B b0 b1)
  : let X0 ≔ r0 .s0 .B in
    let X1 ≔ r0 .s1 .B in
    let X2 ≔ r0 .s2 .B in
    let P0 : X0 → Type ≔ y ↦ q .s0 .B y b0 in
    let P1 : X1 → Type ≔ y ↦ q .s1 .B y b1 in
    let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
      ≔ y ⤇ sym (q .s2 .B) y b2 in
    let u0 : Pair X0 P0 ≔ (q .z0 .fst .trl b0, q .z0 .fst .liftl b0) in
    let u1 : Pair X1 P1 ≔ (q .z1 .fst .trl b1, q .z1 .fst .liftl b1) in
    let v ≔ sym (rel forward_replace_first q w (q .z0) (q .z1)) in
    let z ≔ sym (w .fst) in
    eq (rel Pair X2 P2 u0 u1) (v .trl.1 b2, v .liftl.1 b2)
      (z .trl.1 b2, z .liftl.1 b2)
  ≔
  let X0 ≔ r0 .s0 .B in
  let X1 ≔ r0 .s1 .B in
  let X2 ≔ r0 .s2 .B in
  let P0 : X0 → Type ≔ y ↦ q .s0 .B y b0 in
  let P1 : X1 → Type ≔ y ↦ q .s1 .B y b1 in
  let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
    ≔ y ⤇ sym (q .s2 .B) y b2 in
  let u0 : Pair X0 P0 ≔ (q .z0 .fst .trl b0, q .z0 .fst .liftl b0) in
  let u1 : Pair X1 P1 ≔ (q .z1 .fst .trl b1, q .z1 .fst .liftl b1) in
  let k0 ≔ rel forward_cancel_at (q .s0) (q .z0) (q .z0) in
  let k1 ≔ rel forward_cancel_at (q .s1) (q .z1) (q .z1) in
  let h0
    ≔ rel common_source_self_obs (q .s0 .A) (q .s0 .B) (q .s0 .e)
        (q .s0 .Af) (q .z0 .fst) (q .z0 .snd) in
  let h1
    ≔ rel common_source_self_obs (q .s1 .A) (q .s1 .B) (q .s1 .e)
        (q .s1 .Af) (q .z1 .fst) (q .z1 .snd) in
  let z ≔ sym (w .fst) in
  replace_pair_self X0 X1 X2 P0 P1 P2 u0 u1 (k0 .trl b0, k0 .liftl b0)
    (k1 .trl b1, k1 .liftl b1) (h0 .left b0) (h1 .left b1)
    (z .trl.1 b2, z .liftl.1 b2)

def backward_fresh_right_self_unit (r0 r1 : BackwardBoundary)
  (q : Br BackwardBoundary r0 r1) (w0 : BackwardBoundaryFibre r0)
  (w1 : BackwardBoundaryFibre r1) (w : Br BackwardBoundaryFibre q w0 w1)
  (b0 : r0 .s0 .A) (b1 : r0 .s1 .A) (b2 : r0 .s2 .A b0 b1)
  : let X0 ≔ r1 .s0 .A in
    let X1 ≔ r1 .s1 .A in
    let X2 ≔ r1 .s2 .A in
    let P0 : X0 → Type ≔ y ↦ q .s0 .A b0 y in
    let P1 : X1 → Type ≔ y ↦ q .s1 .A b1 y in
    let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
      ≔ y ⤇ sym (q .s2 .A) b2 y in
    let u0 : Pair X0 P0 ≔ (q .z0 .fst .trr b0, q .z0 .fst .liftr b0) in
    let u1 : Pair X1 P1 ≔ (q .z1 .fst .trr b1, q .z1 .fst .liftr b1) in
    let v ≔ sym (rel backward_replace_first q w (q .z0) (q .z1)) in
    let z ≔ sym (w .fst) in
    eq (rel Pair X2 P2 u0 u1) (v .trr.1 b2, v .liftr.1 b2)
      (z .trr.1 b2, z .liftr.1 b2)
  ≔
  let X0 ≔ r1 .s0 .A in
  let X1 ≔ r1 .s1 .A in
  let X2 ≔ r1 .s2 .A in
  let P0 : X0 → Type ≔ y ↦ q .s0 .A b0 y in
  let P1 : X1 → Type ≔ y ↦ q .s1 .A b1 y in
  let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
    ≔ y ⤇ sym (q .s2 .A) b2 y in
  let u0 : Pair X0 P0 ≔ (q .z0 .fst .trr b0, q .z0 .fst .liftr b0) in
  let u1 : Pair X1 P1 ≔ (q .z1 .fst .trr b1, q .z1 .fst .liftr b1) in
  let k0 ≔ rel backward_cancel_at (q .s0) (q .z0) (q .z0) in
  let k1 ≔ rel backward_cancel_at (q .s1) (q .z1) (q .z1) in
  let h0
    ≔ rel common_target_self_obs (q .s0 .A) (q .s0 .B) (q .s0 .e)
        (q .z0 .fst) (q .s0 .Bf) (q .z0 .snd) in
  let h1
    ≔ rel common_target_self_obs (q .s1 .A) (q .s1 .B) (q .s1 .e)
        (q .z1 .fst) (q .s1 .Bf) (q .z1 .snd) in
  let z ≔ sym (w .fst) in
  replace_pair_self_reversed X0 X1 X2 P0 P1 P2 u0 u1
    (k0 .trr b0, k0 .liftr b0) (k1 .trr b1, k1 .liftr b1) (h0 .right b0)
    (h1 .right b1) (z .trr.1 b2, z .liftr.1 b2)

def backward_fresh_left_self_unit (r0 r1 : BackwardBoundary)
  (q : Br BackwardBoundary r0 r1) (w0 : BackwardBoundaryFibre r0)
  (w1 : BackwardBoundaryFibre r1) (w : Br BackwardBoundaryFibre q w0 w1)
  (b0 : r1 .s0 .A) (b1 : r1 .s1 .A) (b2 : r1 .s2 .A b0 b1)
  : let X0 ≔ r0 .s0 .A in
    let X1 ≔ r0 .s1 .A in
    let X2 ≔ r0 .s2 .A in
    let P0 : X0 → Type ≔ y ↦ q .s0 .A y b0 in
    let P1 : X1 → Type ≔ y ↦ q .s1 .A y b1 in
    let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
      ≔ y ⤇ sym (q .s2 .A) y b2 in
    let u0 : Pair X0 P0 ≔ (q .z0 .fst .trl b0, q .z0 .fst .liftl b0) in
    let u1 : Pair X1 P1 ≔ (q .z1 .fst .trl b1, q .z1 .fst .liftl b1) in
    let v ≔ sym (rel backward_replace_first q w (q .z0) (q .z1)) in
    let z ≔ sym (w .fst) in
    eq (rel Pair X2 P2 u0 u1) (v .trl.1 b2, v .liftl.1 b2)
      (z .trl.1 b2, z .liftl.1 b2)
  ≔
  let X0 ≔ r0 .s0 .A in
  let X1 ≔ r0 .s1 .A in
  let X2 ≔ r0 .s2 .A in
  let P0 : X0 → Type ≔ y ↦ q .s0 .A y b0 in
  let P1 : X1 → Type ≔ y ↦ q .s1 .A y b1 in
  let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
    ≔ y ⤇ sym (q .s2 .A) y b2 in
  let u0 : Pair X0 P0 ≔ (q .z0 .fst .trl b0, q .z0 .fst .liftl b0) in
  let u1 : Pair X1 P1 ≔ (q .z1 .fst .trl b1, q .z1 .fst .liftl b1) in
  let k0 ≔ rel backward_cancel_at (q .s0) (q .z0) (q .z0) in
  let k1 ≔ rel backward_cancel_at (q .s1) (q .z1) (q .z1) in
  let h0
    ≔ rel common_target_self_obs (q .s0 .A) (q .s0 .B) (q .s0 .e)
        (q .z0 .fst) (q .s0 .Bf) (q .z0 .snd) in
  let h1
    ≔ rel common_target_self_obs (q .s1 .A) (q .s1 .B) (q .s1 .e)
        (q .z1 .fst) (q .s1 .Bf) (q .z1 .snd) in
  let z ≔ sym (w .fst) in
  replace_pair_self_reversed X0 X1 X2 P0 P1 P2 u0 u1
    (k0 .trl b0, k0 .liftl b0) (k1 .trl b1, k1 .liftl b1) (h0 .left b0)
    (h1 .left b1) (z .trl.1 b2, z .liftl.1 b2)

