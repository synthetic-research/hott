import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/product_boundary"
import "../boundary/section_lifts"
import "comparison_tower"
import "observation_families"
import "forward"
import "tower_lifts"
import "diagonal_lifts"

{` The forward child is an ordinary section of full comparison pairs.
This presentation does not forget a higher-codata method of ForwardObservations. `}
def ForwardSectionPackage : Family
  ≔ ProductFamily CompatibleSectionFamily
      (ProductFamily CompatibleSectionFamily (SectionFamily ForwardFamily))

def forward_section_rep
  : Rep ForwardObservationFamily ForwardSectionPackage
  ≔ (
  base ≔ r ↦ (
    forward_right r,
    (forward_left r, (I ≔ ForwardChildInput r, state ≔ forward_child r))),
  fibre ≔ r ↦ (
    to ≔ z ↦ (right ≔ z .fst, left ≔ z .snd .fst, children ≔ z .snd .snd),
    fro ≔ z ↦ (z .right, (z .left, z .children)),
    fro_to ≔ z ↦ rfl.,
    to_fro ≔ z ↦ rfl.,
    to_fro_to ≔ z ↦ rfl.))

def ForwardObservationPackageAt (n : Dim) : Family
  ≔ ProductFamily (boundary_n n CompatibleSectionFamily)
      (ProductFamily (boundary_n n CompatibleSectionFamily)
         (SectionFamily (boundary_n n ForwardFamily)))

def forward_package_rep_n (n : Dim)
  : Rep (boundary_n n ForwardSectionPackage)
      (ForwardObservationPackageAt n)
  ≔
  let A ≔ CompatibleSectionFamily in
  let C ≔ SectionFamily ForwardFamily in
  let U ≔ boundary_n n A in
  let V ≔ boundary_n n C in
  let W ≔ SectionFamily (boundary_n n ForwardFamily) in
  let H ≔ ProductFamily U (boundary_n n (ProductFamily A C)) in
  let K ≔ ProductFamily U (ProductFamily U V) in
  rep_compose (boundary_n n ForwardSectionPackage) H
    (ForwardObservationPackageAt n) (product_rep_n n A (ProductFamily A C))
    (rep_compose H K (ForwardObservationPackageAt n)
       (product_rep U (boundary_n n (ProductFamily A C)) U
          (ProductFamily U V) (rep_id U) (product_rep_n n A C))
       (product_rep U (ProductFamily U V) U (ProductFamily U W) (rep_id U)
          (product_rep U V U W (rep_id U) (section_rep_n n ForwardFamily))))

def forward_observation_lift_rep (n : Dim)
  : Rep (boundary_n n ForwardObservationFamily)
      (ForwardObservationPackageAt n)
  ≔ rep_compose (boundary_n n ForwardObservationFamily)
      (boundary_n n ForwardSectionPackage) (ForwardObservationPackageAt n)
      (rep_n n ForwardObservationFamily ForwardSectionPackage
         forward_section_rep) (forward_package_rep_n n)

def ForwardObservationInput (n : Dim)
  (s : (boundary_n n ForwardObservationFamily) .base)
  : Type
  ≔ (forward_observation_lift_rep n .base s) .snd .snd .I

{` Only the local CompatibleSection packages use a next-depth filler. Those are
already unconditional at every depth; the comparison lift is at n. `}
def compatible_section_lifts_n (n : Dim)
  : LiftOps ((boundary_n n CompatibleSectionFamily) .base)
      ((boundary_n n CompatibleSectionFamily) .fibre)
  ≔ lifts_from_two_depths CompatibleSectionFamily n
      (compatible_section_fill_n n) (compatible_section_fill_n (suc. n))

def forward_package_right (n : Dim)
  (l : LiftOps ((boundary_n n ForwardFamily) .base)
         ((boundary_n n ForwardFamily) .fibre))
  (s0 s1 : (ForwardObservationPackageAt n) .base)
  (s2 : Br ((ForwardObservationPackageAt n) .base) s0 s1)
  (c : (b : s1 .snd .snd .I)
       → Contr
           (SourceInput (s0 .snd .snd .I) (s1 .snd .snd .I)
              (s2 .snd .snd .I) b))
  : RightLiftAt (ForwardObservationPackageAt n) s0 s1 s2
  ≔ a ↦
  let k ≔ compatible_section_lifts_n n in
  let r ≔ k .right (s0 .fst) (s1 .fst) (s2 .fst) (a .fst) in
  let t
    ≔ k .right (s0 .snd .fst) (s1 .snd .fst) (s2 .snd .fst) (a .snd .fst)
    in
  let i
    ≔ section_right (boundary_n n ForwardFamily) l (s0 .snd .snd)
        (s1 .snd .snd) (s2 .snd .snd) c (a .snd .snd) in
  ((r .fst, (t .fst, i .fst)), (r .snd, (t .snd, i .snd)))

def forward_package_left (n : Dim)
  (l : LiftOps ((boundary_n n ForwardFamily) .base)
         ((boundary_n n ForwardFamily) .fibre))
  (s0 s1 : (ForwardObservationPackageAt n) .base)
  (s2 : Br ((ForwardObservationPackageAt n) .base) s0 s1)
  (c : (a : s0 .snd .snd .I)
       → Contr
           (TargetInput (s0 .snd .snd .I) (s1 .snd .snd .I)
              (s2 .snd .snd .I) a))
  : LeftLiftAt (ForwardObservationPackageAt n) s0 s1 s2
  ≔ b ↦
  let k ≔ compatible_section_lifts_n n in
  let r ≔ k .left (s0 .fst) (s1 .fst) (s2 .fst) (b .fst) in
  let t
    ≔ k .left (s0 .snd .fst) (s1 .snd .fst) (s2 .snd .fst) (b .snd .fst) in
  let i
    ≔ section_left (boundary_n n ForwardFamily) l (s0 .snd .snd)
        (s1 .snd .snd) (s2 .snd .snd) c (b .snd .snd) in
  ((r .fst, (t .fst, i .fst)), (r .snd, (t .snd, i .snd)))

{` Actual one-sided extensions of full forward observation sections at
variable depth, restricted to contractible input slices. They do not
construct a lift of the unprojected comparison fibre. `}
def forward_observation_right_n (n : Dim)
  (l : LiftOps ((boundary_n n ForwardFamily) .base)
         ((boundary_n n ForwardFamily) .fibre))
  (s0 s1 : (boundary_n n ForwardObservationFamily) .base)
  (s2 : Br ((boundary_n n ForwardObservationFamily) .base) s0 s1)
  (c : (b : ForwardObservationInput n s1)
       → Contr
           (SourceInput (ForwardObservationInput n s0)
              (ForwardObservationInput n s1)
              (rel (ForwardObservationInput n) s2) b))
  : RightLiftAt (boundary_n n ForwardObservationFamily) s0 s1 s2
  ≔
  let u ≔ forward_observation_lift_rep n in
  rep_right_at (boundary_n n ForwardObservationFamily)
    (ForwardObservationPackageAt n) u s0 s1 s2
    (forward_package_right n l (u .base s0) (u .base s1) (rel (u .base) s2)
       c)

def forward_observation_left_n (n : Dim)
  (l : LiftOps ((boundary_n n ForwardFamily) .base)
         ((boundary_n n ForwardFamily) .fibre))
  (s0 s1 : (boundary_n n ForwardObservationFamily) .base)
  (s2 : Br ((boundary_n n ForwardObservationFamily) .base) s0 s1)
  (c : (a : ForwardObservationInput n s0)
       → Contr
           (TargetInput (ForwardObservationInput n s0)
              (ForwardObservationInput n s1)
              (rel (ForwardObservationInput n) s2) a))
  : LeftLiftAt (boundary_n n ForwardObservationFamily) s0 s1 s2
  ≔
  let u ≔ forward_observation_lift_rep n in
  rep_left_at (boundary_n n ForwardObservationFamily)
    (ForwardObservationPackageAt n) u s0 s1 s2
    (forward_package_left n l (u .base s0) (u .base s1) (rel (u .base) s2)
       c)
