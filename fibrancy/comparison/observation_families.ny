import "../foundations/fibrancy_transfer"
import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "backward_specs"
import "../boundary/compatible_sections"
import "../boundary/hereditary_inhabitance"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/split_sections"
import "../boundary/product_boundary"
import "comparison_tower"
import "forward"
import "backward"

{` Uniform assembly of every ordinary projection in one distinguished
direction. Full codata assembly is not claimed by these maps. `}
def CompatibleSectionFamily : Family ≔ (
  base ≔ SectionSpec,
  fibre ≔ CompatibleSection)

def compatible_section_fill_n (n : Dim) : FillAt n CompatibleSectionFamily
  ≔ all_fillers_from_hereditary CompatibleSectionFamily
      hereditary_compatible_section n

def ForwardObservationFamily : Family ≔ (
  base ≔ ForwardBoundary,
  fibre ≔ ForwardObservations)

def BackwardObservationFamily : Family ≔ (
  base ≔ BackwardBoundary,
  fibre ≔ BackwardObservations)

def forward_child_shape (r : ForwardBoundary) : SplitShape ForwardFamily
  ≔ (
  A ≔ ForwardChildInput r,
  B ≔ ForwardChildInput r,
  e ≔ id_eqv (ForwardChildInput r),
  O ≔ b ↦ isFibrant (forward_child r b .B),
  Code ≔ b ↦
    FibrancyComparison (forward_child r b .A) (forward_child r b .B)
      (forward_child r b .e) (forward_child r b .Af),
  state ≔ forward_child r,
  rep ≔ b ↦ id_eqv (ForwardFibre (forward_child r b)))

def backward_child_shape (r : BackwardBoundary) : SplitShape BackwardFamily
  ≔ (
  A ≔ BackwardBInput r,
  B ≔ BackwardAInput r,
  e ≔ backward_input_eqv r,
  O ≔ BackwardChildObs r,
  Code ≔ BackwardChildComparison r,
  state ≔ backward_child r,
  rep ≔ b ↦ id_eqv (BackwardFibre (backward_child r b)))

def ObservationPackage (G : Family) : Family
  ≔ ProductFamily CompatibleSectionFamily
      (ProductFamily CompatibleSectionFamily (SplitFamily G))

def forward_observation_base (r : ForwardBoundary)
  : (ObservationPackage ForwardFamily) .base
  ≔ (forward_right r, (forward_left r, forward_child_shape r))

def backward_observation_base (r : BackwardBoundary)
  : (ObservationPackage BackwardFamily) .base
  ≔ (backward_right r, (backward_left r, backward_child_shape r))

def forward_observation_rep
  : Rep ForwardObservationFamily (ObservationPackage ForwardFamily)
  ≔ (
  base ≔ forward_observation_base,
  fibre ≔ r ↦ (
    to ≔ z ↦ (
      right ≔ z .fst,
      left ≔ z .snd .fst,
      children ≔ b ↦ (z .snd .snd .obs b, z .snd .snd .wit b)),
    fro ≔ z ↦ (
      z .right,
      (z .left,
       (obs ≔ b ↦ z .children b .fst, wit ≔ b ↦ z .children b .snd))),
    fro_to ≔ z ↦ rfl.,
    to_fro ≔ z ↦ rfl.,
    to_fro_to ≔ z ↦ rfl.))

def backward_observation_rep
  : Rep BackwardObservationFamily (ObservationPackage BackwardFamily)
  ≔ (
  base ≔ backward_observation_base,
  fibre ≔ r ↦ (
    to ≔ z ↦ (
      right ≔ z .fst,
      left ≔ z .snd .fst,
      children ≔ (obs ≔ z .snd .snd .obs, wit ≔ z .snd .snd .wit)),
    fro ≔ z ↦ (
      z .right,
      (z .left, (obs ≔ z .children .obs, wit ≔ z .children .wit))),
    fro_to ≔ z ↦ rfl.,
    to_fro ≔ z ↦ rfl.,
    to_fro_to ≔ z ↦ rfl.))

def package_fill_n (n : Dim) (G : Family) (f : FillAt n G)
  : FillAt n (ObservationPackage G)
  ≔ product_fill_n n CompatibleSectionFamily
      (ProductFamily CompatibleSectionFamily (SplitFamily G))
      (compatible_section_fill_n n)
      (product_fill_n n CompatibleSectionFamily (SplitFamily G)
         (compatible_section_fill_n n) (split_fill_n n G f))

def forward_observation_fill_n (n : Dim) (f : FillAt n ForwardFamily)
  : FillAt n ForwardObservationFamily
  ≔ pull_fill_n n ForwardObservationFamily
      (ObservationPackage ForwardFamily) forward_observation_rep
      (package_fill_n n ForwardFamily f)

def backward_observation_fill_n (n : Dim) (f : FillAt n BackwardFamily)
  : FillAt n BackwardObservationFamily
  ≔ pull_fill_n n BackwardObservationFamily
      (ObservationPackage BackwardFamily) backward_observation_rep
      (package_fill_n n BackwardFamily f)

def forward_boundary_of_base (r : BoundaryBase ForwardFamily)
  : ForwardBoundary
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1)

def backward_boundary_of_base (r : BoundaryBase BackwardFamily)
  : BackwardBoundary
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1)

def forward_observe
  : FamMap (boundary_family ForwardFamily) ForwardObservationFamily
  ≔ (
  base ≔ forward_boundary_of_base,
  fibre ≔ s ↦ forward_observations (forward_boundary_of_base s))

def backward_observe
  : FamMap (boundary_family BackwardFamily) BackwardObservationFamily
  ≔ (
  base ≔ backward_boundary_of_base,
  fibre ≔ s ↦ backward_observations (backward_boundary_of_base s))

{` On an arbitrary successor boundary, supply the projected step in
the distinguished direction. Shift represents the iteration order;
map_n projects every prescribed face, not just the vertices. `}
def ForwardProjection (n : Dim)
  (r : (boundary_n (suc. n) ForwardFamily) .base)
  : Type
  ≔
  let q ≔ shift_rep n ForwardFamily .base r in
  let m
    ≔ map_n n (boundary_family ForwardFamily) ForwardObservationFamily
        forward_observe in
  (boundary_n n ForwardObservationFamily) .fibre (m .base q)

def BackwardProjection (n : Dim)
  (r : (boundary_n (suc. n) BackwardFamily) .base)
  : Type
  ≔
  let q ≔ shift_rep n BackwardFamily .base r in
  let m
    ≔ map_n n (boundary_family BackwardFamily) BackwardObservationFamily
        backward_observe in
  (boundary_n n BackwardObservationFamily) .fibre (m .base q)

def forward_projection (n : Dim)
  (r : (boundary_n (suc. n) ForwardFamily) .base)
  (z : (boundary_n (suc. n) ForwardFamily) .fibre r)
  : ForwardProjection n r
  ≔
  let u ≔ shift_rep n ForwardFamily in
  let q ≔ u .base r in
  (map_n n (boundary_family ForwardFamily) ForwardObservationFamily
     forward_observe) .fibre q (u .fibre r .fro z)

def backward_projection (n : Dim)
  (r : (boundary_n (suc. n) BackwardFamily) .base)
  (z : (boundary_n (suc. n) BackwardFamily) .fibre r)
  : BackwardProjection n r
  ≔
  let u ≔ shift_rep n BackwardFamily in
  let q ≔ u .base r in
  (map_n n (boundary_family BackwardFamily) BackwardObservationFamily
     backward_observe) .fibre q (u .fibre r .fro z)

def forward_projected_successor (n : Dim) (f : FillAt n ForwardFamily)
  (r : (boundary_n (suc. n) ForwardFamily) .base)
  : ForwardProjection n r
  ≔
  let q ≔ shift_rep n ForwardFamily .base r in
  forward_observation_fill_n n f
    ((map_n n (boundary_family ForwardFamily) ForwardObservationFamily
        forward_observe) .base q)

def backward_projected_successor (n : Dim) (f : FillAt n BackwardFamily)
  (r : (boundary_n (suc. n) BackwardFamily) .base)
  : BackwardProjection n r
  ≔
  let q ≔ shift_rep n BackwardFamily .base r in
  backward_observation_fill_n n f
    ((map_n n (boundary_family BackwardFamily) BackwardObservationFamily
        backward_observe) .base q)
