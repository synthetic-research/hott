import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/product_boundary"
import "../boundary/split_sections"
import "../boundary/section_lifts"
import "../boundary/fibrant_sigma"
import "../boundary/fibrant_slices"
import "../boundary/fibrant_split"
import "comparison_tower"
import "observation_families"
import "backward"
import "forward_observation_lifts"
import "tower_lifts"

{` Retain the entire backward observations with their two different
packed input domains, and derive their fibrancy from the supplied
mathematical witnesses on the boundary. `}
def BackwardObservationPackageAt (n : Dim) : Family
  ≔ ProductFamily (boundary_n n CompatibleSectionFamily)
      (ProductFamily (boundary_n n CompatibleSectionFamily)
         (SplitFamily (boundary_n n BackwardFamily)))

def BackwardObservationRep (n : Dim) : Type ≔ sig (
  rep : Rep (boundary_n n BackwardObservationFamily)
          (BackwardObservationPackageAt n),
  af : (s : (boundary_n n BackwardObservationFamily) .base)
       → isFibrant ((rep .base s) .snd .snd .A),
  bf : (s : (boundary_n n BackwardObservationFamily) .base)
       → isFibrant ((rep .base s) .snd .snd .B) )

def backward_observation_rep_n (n : Dim) : BackwardObservationRep n
  ≔ match n [
| zero. ↦ (
    rep ≔ backward_observation_rep,
    af ≔ r ↦ fibrant_pair (r .s0 .B) (r .s1 .B) (r .s0 .Bf) (r .s1 .Bf),
    bf ≔ r ↦ fibrant_pair (r .s0 .A) (r .s1 .A) (r .z0 .fst) (r .z1 .fst))
| suc. k ↦
    let G ≔ boundary_n k BackwardObservationFamily in
    let U ≔ boundary_n k CompatibleSectionFamily in
    let V ≔ boundary_n k BackwardFamily in
    let W ≔ SplitFamily V in
    let H ≔ BackwardObservationPackageAt k in
    let X
      ≔ ProductFamily (boundary_family U)
          (boundary_family (ProductFamily U W)) in
    let Y
      ≔ ProductFamily (boundary_family U)
          (ProductFamily (boundary_family U) (boundary_family W)) in
    let Z ≔ BackwardObservationPackageAt (suc. k) in
    let a ≔ backward_observation_rep_n k in
    let p
      ≔ rep_compose (boundary_family G) (boundary_family H) X
          (rep_boundary G H (a .rep))
          (product_boundary_rep U (ProductFamily U W)) in
    let q
      ≔ product_rep (boundary_family U)
          (boundary_family (ProductFamily U W)) (boundary_family U)
          (ProductFamily (boundary_family U) (boundary_family W))
          (rep_id (boundary_family U)) (product_boundary_rep U W) in
    let t
      ≔ product_rep (boundary_family U)
          (ProductFamily (boundary_family U) (boundary_family W))
          (boundary_family U)
          (ProductFamily (boundary_family U)
             (SplitFamily (boundary_family V)))
          (rep_id (boundary_family U))
          (product_rep (boundary_family U) (boundary_family W)
             (boundary_family U) (SplitFamily (boundary_family V))
             (rep_id (boundary_family U)) (split_boundary_rep V)) in
    (rep ≔ rep_compose (boundary_family G) X Z p (rep_compose X Y Z q t),
     af ≔ r ↦
       let I : G .base → Type ≔ s ↦ (a .rep .base s) .snd .snd .A in
       fibrant_inputs (I (r .s0)) (I (r .s1)) (rel I (r .s2))
         (a .af (r .s0)) (a .af (r .s1)) (rel (a .af) (r .s2)),
     bf ≔ r ↦
       let I : G .base → Type ≔ s ↦ (a .rep .base s) .snd .snd .B in
       fibrant_inputs (I (r .s0)) (I (r .s1)) (rel I (r .s2))
         (a .bf (r .s0)) (a .bf (r .s1)) (rel (a .bf) (r .s2)))]

def backward_package_right (n : Dim)
  (c : (s : (boundary_n n BackwardFamily) .base)
       → isFibrant ((boundary_n n BackwardFamily) .fibre s))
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
    ≔ split_fibrant_right (boundary_n n BackwardFamily) c (s0 .snd .snd)
        (s1 .snd .snd) (s2 .snd .snd) af0 af1 af2 (a .snd .snd) in
  ((r .fst, (t .fst, i .fst)), (r .snd, (t .snd, i .snd)))

def backward_package_left (n : Dim)
  (c : (s : (boundary_n n BackwardFamily) .base)
       → isFibrant ((boundary_n n BackwardFamily) .fibre s))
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
    ≔ split_fibrant_left (boundary_n n BackwardFamily) c (s0 .snd .snd)
        (s1 .snd .snd) (s2 .snd .snd) af0 af1 af2 (b .snd .snd) in
  ((r .fst, (t .fst, i .fst)), (r .snd, (t .snd, i .snd)))

{` Both directions choose the opposite split section and its bridge
with no outer function extensionality or contractible-input hypothesis.
Pointwise full fibrancy, not merely ordinary lifts, is the input. `}
def backward_observation_fibrant_lifts (n : Dim)
  (c : (s : (boundary_n n BackwardFamily) .base)
       → isFibrant ((boundary_n n BackwardFamily) .fibre s))
  : LiftOps ((boundary_n n BackwardObservationFamily) .base)
      ((boundary_n n BackwardObservationFamily) .fibre)
  ≔
  let u ≔ backward_observation_rep_n n in
  let G ≔ boundary_n n BackwardObservationFamily in
  let H ≔ BackwardObservationPackageAt n in
  (right ≔ s0 s1 s2 ↦
     rep_right_at G H (u .rep) s0 s1 s2
       (backward_package_right n c (u .rep .base s0) (u .rep .base s1)
          (rel (u .rep .base) s2) (u .af s0) (u .af s1) (rel (u .af) s2)),
   left ≔ s0 s1 s2 ↦
     rep_left_at G H (u .rep) s0 s1 s2
       (backward_package_left n c (u .rep .base s0) (u .rep .base s1)
          (rel (u .rep .base) s2) (u .af s0) (u .af s1) (rel (u .af) s2)))
