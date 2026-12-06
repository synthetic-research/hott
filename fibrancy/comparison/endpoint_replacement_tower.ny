import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/parameter_factor"
import "comparison_tower"
import "observation_families"
import "forward"
import "backward"
import "identity_action_tower"
import "endpoint_replacement"

{` The base retains the old and new endpoints over identical mathematical
states. Only the existing complete relative witness is the input fibre. `}
def ForwardEndpointPatchState : Type ≔ sig (
  r : RelativeState,
  v0 : ForwardFibre (r .s0),
  v1 : ForwardFibre (r .s1) )

def ForwardEndpointPatchFamily : Family ≔ (
  base ≔ ForwardEndpointPatchState,
  fibre ≔ p ↦ RelativeFibre (p .r))

def forward_endpoint_old
  : FamMap ForwardEndpointPatchFamily (boundary_family ForwardFamily)
  ≔ (
  base ≔ p ↦ (
    s0 ≔ p .r .s0,
    s1 ≔ p .r .s1,
    s2 ≔ p .r .s2,
    z0 ≔ p .r .z0,
    z1 ≔ p .r .z1),
  fibre ≔ p w ↦ w)

def forward_endpoint_new
  : FamMap ForwardEndpointPatchFamily (boundary_family ForwardFamily)
  ≔ (
  base ≔ p ↦ (
    s0 ≔ p .r .s0,
    s1 ≔ p .r .s1,
    s2 ≔ p .r .s2,
    z0 ≔ p .v0,
    z1 ≔ p .v1),
  fibre ≔ p w ↦ forward_replace (p .r) w (p .v0) (p .v1))

def forward_longitudinal
  : FamMap (boundary_family ForwardFamily) (StepPackage ForwardFamily)
  ≔ (
  base ≔ r ↦ forward_step_rep .base (forward_step_relative r),
  fibre ≔ r w ↦
    forward_step_rep
      .fibre (forward_step_relative r)
      .fro (encode_step (forward_step_relative r) w))

def forward_endpoint_step_law
  : eq (FamMap ForwardEndpointPatchFamily (StepPackage ForwardFamily))
      (map_compose ForwardEndpointPatchFamily
         (boundary_family ForwardFamily) (StepPackage ForwardFamily)
         forward_endpoint_old forward_longitudinal)
      (map_compose ForwardEndpointPatchFamily
         (boundary_family ForwardFamily) (StepPackage ForwardFamily)
         forward_endpoint_new forward_longitudinal)
  ≔ rfl.

def forward_endpoint_patch_n (n : Dim)
  : FamMap (boundary_n n ForwardEndpointPatchFamily)
      (boundary_n n (boundary_family ForwardFamily))
  ≔ map_n n ForwardEndpointPatchFamily (boundary_family ForwardFamily)
      forward_endpoint_new

{` Equality of the entire longitudinal map, not just pointwise equality
of a first projection. All additional boundary axes are retained. `}
def forward_endpoint_step_n (n : Dim)
  : let G ≔ ForwardEndpointPatchFamily in
    let H ≔ boundary_family ForwardFamily in
    let K ≔ StepPackage ForwardFamily in
    eq (FamMap (boundary_n n G) (boundary_n n K))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (map_n n G H forward_endpoint_old)
         (map_n n H K forward_longitudinal))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (forward_endpoint_patch_n n) (map_n n H K forward_longitudinal))
  ≔
  let G ≔ ForwardEndpointPatchFamily in
  let H ≔ boundary_family ForwardFamily in
  let K ≔ StepPackage ForwardFamily in
  let D ≔ FamMap (boundary_n n G) (boundary_n n K) in
  let u
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (map_n n G H forward_endpoint_old)
        (map_n n H K forward_longitudinal) in
  let v
    ≔ map_n n G K
        (map_compose G H K forward_endpoint_old forward_longitudinal) in
  let w
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (forward_endpoint_patch_n n) (map_n n H K forward_longitudinal) in
  eq.cat D u v w
    (eq.inv D v u
       (map_compose_n n G H K forward_endpoint_old forward_longitudinal))
    (map_compose_n n G H K forward_endpoint_new forward_longitudinal)

def BackwardEndpointPatchState : Type ≔ sig (
  r : BackRelativeState,
  v0 : BackFibre (r .s0),
  v1 : BackFibre (r .s1) )

def BackwardEndpointPatchFamily : Family ≔ (
  base ≔ BackwardEndpointPatchState,
  fibre ≔ p ↦ BackRelative (p .r))

def backward_endpoint_old
  : FamMap BackwardEndpointPatchFamily (boundary_family BackwardFamily)
  ≔ (
  base ≔ p ↦ (
    s0 ≔ p .r .s0,
    s1 ≔ p .r .s1,
    s2 ≔ p .r .s2,
    z0 ≔ p .r .z0,
    z1 ≔ p .r .z1),
  fibre ≔ p w ↦ w)

def backward_endpoint_new
  : FamMap BackwardEndpointPatchFamily (boundary_family BackwardFamily)
  ≔ (
  base ≔ p ↦ (
    s0 ≔ p .r .s0,
    s1 ≔ p .r .s1,
    s2 ≔ p .r .s2,
    z0 ≔ p .v0,
    z1 ≔ p .v1),
  fibre ≔ p w ↦ backward_replace (p .r) w (p .v0) (p .v1))

def backward_longitudinal
  : FamMap (boundary_family BackwardFamily) (StepPackage BackwardFamily)
  ≔ (
  base ≔ r ↦ backward_step_rep .base (backward_step_relative r),
  fibre ≔ r w ↦
    backward_step_rep
      .fibre (backward_step_relative r)
      .fro (encode_back (backward_step_relative r) w))

def backward_endpoint_step_law
  : eq (FamMap BackwardEndpointPatchFamily (StepPackage BackwardFamily))
      (map_compose BackwardEndpointPatchFamily
         (boundary_family BackwardFamily) (StepPackage BackwardFamily)
         backward_endpoint_old backward_longitudinal)
      (map_compose BackwardEndpointPatchFamily
         (boundary_family BackwardFamily) (StepPackage BackwardFamily)
         backward_endpoint_new backward_longitudinal)
  ≔ rfl.

def backward_endpoint_patch_n (n : Dim)
  : FamMap (boundary_n n BackwardEndpointPatchFamily)
      (boundary_n n (boundary_family BackwardFamily))
  ≔ map_n n BackwardEndpointPatchFamily (boundary_family BackwardFamily)
      backward_endpoint_new

{` Equality of the entire longitudinal map, not just pointwise equality
of a first projection. All additional boundary axes are retained. `}
def backward_endpoint_step_n (n : Dim)
  : let G ≔ BackwardEndpointPatchFamily in
    let H ≔ boundary_family BackwardFamily in
    let K ≔ StepPackage BackwardFamily in
    eq (FamMap (boundary_n n G) (boundary_n n K))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (map_n n G H backward_endpoint_old)
         (map_n n H K backward_longitudinal))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (backward_endpoint_patch_n n) (map_n n H K backward_longitudinal))
  ≔
  let G ≔ BackwardEndpointPatchFamily in
  let H ≔ boundary_family BackwardFamily in
  let K ≔ StepPackage BackwardFamily in
  let D ≔ FamMap (boundary_n n G) (boundary_n n K) in
  let u
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (map_n n G H backward_endpoint_old)
        (map_n n H K backward_longitudinal) in
  let v
    ≔ map_n n G K
        (map_compose G H K backward_endpoint_old backward_longitudinal) in
  let w
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (backward_endpoint_patch_n n) (map_n n H K backward_longitudinal)
    in
  eq.cat D u v w
    (eq.inv D v u
       (map_compose_n n G H K backward_endpoint_old backward_longitudinal))
    (map_compose_n n G H K backward_endpoint_new backward_longitudinal)

