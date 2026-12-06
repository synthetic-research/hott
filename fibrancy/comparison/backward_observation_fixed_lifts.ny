import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/product_boundary"
import "../boundary/split_sections"
import "../boundary/section_lifts"
import "../boundary/fixed_endpoint_transport"
import "../boundary/split_lifts"
import "comparison_tower"
import "observation_families"
import "forward_observation_lifts"
import "backward_observation_fibrant"
import "tower_lifts"

def backward_package_right_from_fixed (n : Dim)
  (l : LiftOps ((boundary_n n BackwardFamily) .base)
         ((boundary_n n BackwardFamily) .fibre))
  (h : FixedEndpointTransport (boundary_n n BackwardFamily))
  (s0 s1 : (BackwardObservationPackageAt n) .base)
  (s2 : Br ((BackwardObservationPackageAt n) .base) s0 s1)
  (af0 : isFibrant (s0 .snd .snd .A)) (af1 : isFibrant (s1 .snd .snd .A))
  (af2 : Br isFibrant (s2 .snd .snd .A) af0 af1)
  : RightLiftAt (BackwardObservationPackageAt n) s0 s1 s2
  ≔ a ↦
  let k ≔ compatible_section_lifts_n n in
  let r ≔ k .right (s0 .fst) (s1 .fst) (s2 .fst) (a .fst) in
  let t
    ≔ k .right (s0 .snd .fst) (s1 .snd .fst) (s2 .snd .fst) (a .snd .fst)
    in
  let i
    ≔ split_right_lift (boundary_n n BackwardFamily) l h (s0 .snd .snd)
        (s1 .snd .snd) (s2 .snd .snd) af0 af1 af2 (a .snd .snd) in
  ((r .fst, (t .fst, i .fst)), (r .snd, (t .snd, i .snd)))

def backward_package_left_from_fixed (n : Dim)
  (l : LiftOps ((boundary_n n BackwardFamily) .base)
         ((boundary_n n BackwardFamily) .fibre))
  (h : FixedEndpointTransport (boundary_n n BackwardFamily))
  (s0 s1 : (BackwardObservationPackageAt n) .base)
  (s2 : Br ((BackwardObservationPackageAt n) .base) s0 s1)
  (af0 : isFibrant (s0 .snd .snd .A)) (af1 : isFibrant (s1 .snd .snd .A))
  (af2 : Br isFibrant (s2 .snd .snd .A) af0 af1)
  : LeftLiftAt (BackwardObservationPackageAt n) s0 s1 s2
  ≔ b ↦
  let k ≔ compatible_section_lifts_n n in
  let r ≔ k .left (s0 .fst) (s1 .fst) (s2 .fst) (b .fst) in
  let t
    ≔ k .left (s0 .snd .fst) (s1 .snd .fst) (s2 .snd .fst) (b .snd .fst) in
  let i
    ≔ split_left_lift (boundary_n n BackwardFamily) l h (s0 .snd .snd)
        (s1 .snd .snd) (s2 .snd .snd) af0 af1 af2 (b .snd .snd) in
  ((r .fst, (t .fst, i .fst)), (r .snd, (t .snd, i .snd)))

{` Both directions choose the opposite split section and its bridge
with no outer function extensionality or contractible-input hypothesis.
The input is ordinary lifts and fixed-opposite relative rebasing,
not full pointwise fibrancy. `}
def backward_observation_lifts_from_fixed (n : Dim)
  (l : LiftOps ((boundary_n n BackwardFamily) .base)
         ((boundary_n n BackwardFamily) .fibre))
  (h : FixedEndpointTransport (boundary_n n BackwardFamily))
  : LiftOps ((boundary_n n BackwardObservationFamily) .base)
      ((boundary_n n BackwardObservationFamily) .fibre)
  ≔
  let u ≔ backward_observation_rep_n n in
  let G ≔ boundary_n n BackwardObservationFamily in
  let H ≔ BackwardObservationPackageAt n in
  (right ≔ s0 s1 s2 ↦
     rep_right_at G H (u .rep) s0 s1 s2
       (backward_package_right_from_fixed n l h (u .rep .base s0)
          (u .rep .base s1) (rel (u .rep .base) s2) (u .af s0) (u .af s1)
          (rel (u .af) s2)),
   left ≔ s0 s1 s2 ↦
     rep_left_at G H (u .rep) s0 s1 s2
       (backward_package_left_from_fixed n l h (u .rep .base s0)
          (u .rep .base s1) (rel (u .rep .base) s2) (u .af s0) (u .af s1)
          (rel (u .af) s2)))
