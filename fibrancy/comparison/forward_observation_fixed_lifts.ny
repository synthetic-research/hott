import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../boundary/hereditary_inhabitance"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/product_boundary"
import "../boundary/section_lifts"
import "../boundary/fixed_endpoint_transport"
import "comparison_tower"
import "observation_families"
import "forward_observation_lifts"
import "observation_input_fibrancy"
import "tower_lifts"

{` A same-depth ordinary comparison lift and restricted relative transport
suffice for the full projected package, with no full output fibrancy. `}
def forward_observation_right_from_fixed (n : Dim)
  (l : LiftOps ((boundary_n n ForwardFamily) .base)
         ((boundary_n n ForwardFamily) .fibre))
  (h : FixedEndpointTransport (boundary_n n ForwardFamily))
  (s0 s1 : (boundary_n n ForwardObservationFamily) .base)
  (s2 : Br ((boundary_n n ForwardObservationFamily) .base) s0 s1)
  : RightLiftAt (boundary_n n ForwardObservationFamily) s0 s1 s2
  ≔
  let m ≔ forward_observation_lift_rep n in
  let q0 ≔ m .base s0 in
  let q1 ≔ m .base s1 in
  let q2 ≔ rel (m .base) s2 in
  rep_right_at (boundary_n n ForwardObservationFamily)
    (ForwardObservationPackageAt n) m s0 s1 s2
    (a ↦
     let k ≔ compatible_section_lifts_n n in
     let r ≔ k .right (q0 .fst) (q1 .fst) (q2 .fst) (a .fst) in
     let t
       ≔ k .right (q0 .snd .fst) (q1 .snd .fst) (q2 .snd .fst)
           (a .snd .fst) in
     let i
       ≔ section_right_inner (boundary_n n ForwardFamily) l h
           (q0 .snd .snd) (q1 .snd .snd) (q2 .snd .snd)
           (forward_source_slice_hereditary n s0 s1 s2) (a .snd .snd) in
     ((r .fst, (t .fst, i .fst)), (r .snd, (t .snd, i .snd))))

def forward_observation_left_from_fixed (n : Dim)
  (l : LiftOps ((boundary_n n ForwardFamily) .base)
         ((boundary_n n ForwardFamily) .fibre))
  (h : FixedEndpointTransport (boundary_n n ForwardFamily))
  (s0 s1 : (boundary_n n ForwardObservationFamily) .base)
  (s2 : Br ((boundary_n n ForwardObservationFamily) .base) s0 s1)
  : LeftLiftAt (boundary_n n ForwardObservationFamily) s0 s1 s2
  ≔
  let m ≔ forward_observation_lift_rep n in
  let q0 ≔ m .base s0 in
  let q1 ≔ m .base s1 in
  let q2 ≔ rel (m .base) s2 in
  rep_left_at (boundary_n n ForwardObservationFamily)
    (ForwardObservationPackageAt n) m s0 s1 s2
    (b ↦
     let k ≔ compatible_section_lifts_n n in
     let r ≔ k .left (q0 .fst) (q1 .fst) (q2 .fst) (b .fst) in
     let t
       ≔ k .left (q0 .snd .fst) (q1 .snd .fst) (q2 .snd .fst) (b .snd .fst)
       in
     let i
       ≔ section_left_inner (boundary_n n ForwardFamily) l h (q0 .snd .snd)
           (q1 .snd .snd) (q2 .snd .snd)
           (forward_target_slice_hereditary n s0 s1 s2) (b .snd .snd) in
     ((r .fst, (t .fst, i .fst)), (r .snd, (t .snd, i .snd))))

def forward_observation_lifts_from_fixed (n : Dim)
  (l : LiftOps ((boundary_n n ForwardFamily) .base)
         ((boundary_n n ForwardFamily) .fibre))
  (h : FixedEndpointTransport (boundary_n n ForwardFamily))
  : LiftOps ((boundary_n n ForwardObservationFamily) .base)
      ((boundary_n n ForwardObservationFamily) .fibre)
  ≔ (
  right ≔ forward_observation_right_from_fixed n l h,
  left ≔ forward_observation_left_from_fixed n l h)
