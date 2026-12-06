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
def ActualFamily : Family ≔ (base ≔ LocalSpec, fibre ≔ Actual)

def actual_fill_n (n : Dim) : FillAt n ActualFamily
  ≔ all_fillers_from_total ActualFamily total_actual n

def ForwardStepFamily : Family ≔ (base ≔ RelativeState, fibre ≔ Step)

def BackwardStepFamily : Family ≔ (
  base ≔ BackRelativeState,
  fibre ≔ BackStep)

def forward_child_shape (r : RelativeState) : SplitShape ForwardFamily ≔ (
  A ≔ ChildInput r,
  B ≔ ChildInput r,
  e ≔ id_eqv (ChildInput r),
  O ≔ b ↦ isFibrant (long_child r b .B),
  Code ≔ b ↦
    FibIso (long_child r b .A) (long_child r b .B) (long_child r b .e)
      (long_child r b .Af),
  state ≔ long_child r,
  rep ≔ b ↦ id_eqv (ForwardFibre (long_child r b)))

def backward_child_shape (r : BackRelativeState)
  : SplitShape BackwardFamily
  ≔ (
  A ≔ BackBInput r,
  B ≔ BackAInput r,
  e ≔ back_input_eqv r,
  O ≔ BackChildObs r,
  Code ≔ BackChildCode r,
  state ≔ back_child r,
  rep ≔ b ↦ id_eqv (BackFibre (back_child r b)))

def StepPackage (G : Family) : Family
  ≔ ProductFamily ActualFamily (ProductFamily ActualFamily (SplitFamily G))

def forward_step_base (r : RelativeState)
  : (StepPackage ForwardFamily) .base
  ≔ (long_right r, (long_left r, forward_child_shape r))

def backward_step_base (r : BackRelativeState)
  : (StepPackage BackwardFamily) .base
  ≔ (back_right r, (back_left r, backward_child_shape r))

def forward_step_rep : Rep ForwardStepFamily (StepPackage ForwardFamily)
  ≔ (
  base ≔ forward_step_base,
  fibre ≔ r ↦ (
    to ≔ z ↦ (
      lr ≔ z .fst,
      ll ≔ z .snd .fst,
      li ≔ b ↦ (z .snd .snd .obs b, z .snd .snd .wit b)),
    fro ≔ z ↦ (
      z .lr,
      (z .ll, (obs ≔ b ↦ z .li b .fst, wit ≔ b ↦ z .li b .snd))),
    fro_to ≔ z ↦ rfl.,
    to_fro ≔ z ↦ rfl.,
    to_fro_to ≔ z ↦ rfl.))

def backward_step_rep : Rep BackwardStepFamily (StepPackage BackwardFamily)
  ≔ (
  base ≔ backward_step_base,
  fibre ≔ r ↦ (
    to ≔ z ↦ (
      lr ≔ z .fst,
      ll ≔ z .snd .fst,
      child ≔ (obs ≔ z .snd .snd .obs, wit ≔ z .snd .snd .wit)),
    fro ≔ z ↦ (z .lr, (z .ll, (obs ≔ z .child .obs, wit ≔ z .child .wit))),
    fro_to ≔ z ↦ rfl.,
    to_fro ≔ z ↦ rfl.,
    to_fro_to ≔ z ↦ rfl.))

def package_fill_n (n : Dim) (G : Family) (f : FillAt n G)
  : FillAt n (StepPackage G)
  ≔ product_fill_n n ActualFamily
      (ProductFamily ActualFamily (SplitFamily G)) (actual_fill_n n)
      (product_fill_n n ActualFamily (SplitFamily G) (actual_fill_n n)
         (split_fill_n n G f))

def forward_step_fill_n (n : Dim) (f : FillAt n ForwardFamily)
  : FillAt n ForwardStepFamily
  ≔ pull_fill_n n ForwardStepFamily (StepPackage ForwardFamily)
      forward_step_rep (package_fill_n n ForwardFamily f)

def backward_step_fill_n (n : Dim) (f : FillAt n BackwardFamily)
  : FillAt n BackwardStepFamily
  ≔ pull_fill_n n BackwardStepFamily (StepPackage BackwardFamily)
      backward_step_rep (package_fill_n n BackwardFamily f)

def forward_step_relative (r : BoundaryBase ForwardFamily) : RelativeState
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1)

def backward_step_relative (r : BoundaryBase BackwardFamily)
  : BackRelativeState
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1)

def forward_observe
  : FamMap (boundary_family ForwardFamily) ForwardStepFamily
  ≔ (
  base ≔ forward_step_relative,
  fibre ≔ s ↦ encode_step (forward_step_relative s))

def backward_observe
  : FamMap (boundary_family BackwardFamily) BackwardStepFamily
  ≔ (
  base ≔ backward_step_relative,
  fibre ≔ s ↦ encode_back (backward_step_relative s))

{` On an arbitrary successor boundary, supply the projected step in
the distinguished direction. Shift represents the iteration order;
map_n projects every prescribed face, not just the vertices. `}
def ForwardProjection (n : Dim)
  (r : (boundary_n (suc. n) ForwardFamily) .base)
  : Type
  ≔
  let q ≔ shift_rep n ForwardFamily .base r in
  let m
    ≔ map_n n (boundary_family ForwardFamily) ForwardStepFamily
        forward_observe in
  (boundary_n n ForwardStepFamily) .fibre (m .base q)

def BackwardProjection (n : Dim)
  (r : (boundary_n (suc. n) BackwardFamily) .base)
  : Type
  ≔
  let q ≔ shift_rep n BackwardFamily .base r in
  let m
    ≔ map_n n (boundary_family BackwardFamily) BackwardStepFamily
        backward_observe in
  (boundary_n n BackwardStepFamily) .fibre (m .base q)

def forward_projection (n : Dim)
  (r : (boundary_n (suc. n) ForwardFamily) .base)
  (z : (boundary_n (suc. n) ForwardFamily) .fibre r)
  : ForwardProjection n r
  ≔
  let u ≔ shift_rep n ForwardFamily in
  let q ≔ u .base r in
  (map_n n (boundary_family ForwardFamily) ForwardStepFamily
     forward_observe) .fibre q (u .fibre r .fro z)

def backward_projection (n : Dim)
  (r : (boundary_n (suc. n) BackwardFamily) .base)
  (z : (boundary_n (suc. n) BackwardFamily) .fibre r)
  : BackwardProjection n r
  ≔
  let u ≔ shift_rep n BackwardFamily in
  let q ≔ u .base r in
  (map_n n (boundary_family BackwardFamily) BackwardStepFamily
     backward_observe) .fibre q (u .fibre r .fro z)

def forward_projected_successor (n : Dim) (f : FillAt n ForwardFamily)
  (r : (boundary_n (suc. n) ForwardFamily) .base)
  : ForwardProjection n r
  ≔
  let q ≔ shift_rep n ForwardFamily .base r in
  forward_step_fill_n n f
    ((map_n n (boundary_family ForwardFamily) ForwardStepFamily
        forward_observe) .base q)

def backward_projected_successor (n : Dim) (f : FillAt n BackwardFamily)
  (r : (boundary_n (suc. n) BackwardFamily) .base)
  : BackwardProjection n r
  ≔
  let q ≔ shift_rep n BackwardFamily .base r in
  backward_step_fill_n n f
    ((map_n n (boundary_family BackwardFamily) BackwardStepFamily
        backward_observe) .base q)
