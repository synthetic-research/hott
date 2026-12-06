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
def ForwardEndpointReplacementState : Type ≔ sig (
  r : ForwardBoundary,
  v0 : ForwardFibre (r .s0),
  v1 : ForwardFibre (r .s1) )

def ForwardEndpointReplacementFamily : Family ≔ (
  base ≔ ForwardEndpointReplacementState,
  fibre ≔ p ↦ ForwardBoundaryFibre (p .r))

def forward_endpoint_old
  : FamMap ForwardEndpointReplacementFamily (boundary_family ForwardFamily)
  ≔ (
  base ≔ p ↦ (
    s0 ≔ p .r .s0,
    s1 ≔ p .r .s1,
    s2 ≔ p .r .s2,
    z0 ≔ p .r .z0,
    z1 ≔ p .r .z1),
  fibre ≔ p w ↦ w)

def forward_endpoint_new
  : FamMap ForwardEndpointReplacementFamily (boundary_family ForwardFamily)
  ≔ (
  base ≔ p ↦ (
    s0 ≔ p .r .s0,
    s1 ≔ p .r .s1,
    s2 ≔ p .r .s2,
    z0 ≔ p .v0,
    z1 ≔ p .v1),
  fibre ≔ p w ↦ forward_replace (p .r) w (p .v0) (p .v1))

def forward_observation_package_map
  : FamMap (boundary_family ForwardFamily)
      (ObservationPackage ForwardFamily)
  ≔ (
  base ≔ r ↦ forward_observation_rep .base (forward_boundary_of_base r),
  fibre ≔ r w ↦
    forward_observation_rep
      .fibre (forward_boundary_of_base r)
      .fro (forward_observations (forward_boundary_of_base r) w))

def forward_endpoint_observations_law
  : eq
      (FamMap ForwardEndpointReplacementFamily
         (ObservationPackage ForwardFamily))
      (map_compose ForwardEndpointReplacementFamily
         (boundary_family ForwardFamily) (ObservationPackage ForwardFamily)
         forward_endpoint_old forward_observation_package_map)
      (map_compose ForwardEndpointReplacementFamily
         (boundary_family ForwardFamily) (ObservationPackage ForwardFamily)
         forward_endpoint_new forward_observation_package_map)
  ≔ rfl.

def forward_endpoint_replacement_n (n : Dim)
  : FamMap (boundary_n n ForwardEndpointReplacementFamily)
      (boundary_n n (boundary_family ForwardFamily))
  ≔ map_n n ForwardEndpointReplacementFamily
      (boundary_family ForwardFamily) forward_endpoint_new

{` Equality of the entire longitudinal map, not just pointwise equality
of a first projection. All additional boundary axes are retained. `}
def forward_endpoint_observations_n (n : Dim)
  : let G ≔ ForwardEndpointReplacementFamily in
    let H ≔ boundary_family ForwardFamily in
    let K ≔ ObservationPackage ForwardFamily in
    eq (FamMap (boundary_n n G) (boundary_n n K))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (map_n n G H forward_endpoint_old)
         (map_n n H K forward_observation_package_map))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (forward_endpoint_replacement_n n)
         (map_n n H K forward_observation_package_map))
  ≔
  let G ≔ ForwardEndpointReplacementFamily in
  let H ≔ boundary_family ForwardFamily in
  let K ≔ ObservationPackage ForwardFamily in
  let D ≔ FamMap (boundary_n n G) (boundary_n n K) in
  let u
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (map_n n G H forward_endpoint_old)
        (map_n n H K forward_observation_package_map) in
  let v
    ≔ map_n n G K
        (map_compose G H K forward_endpoint_old
           forward_observation_package_map) in
  let w
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (forward_endpoint_replacement_n n)
        (map_n n H K forward_observation_package_map) in
  eq.cat D u v w
    (eq.inv D v u
       (map_compose_n n G H K forward_endpoint_old
          forward_observation_package_map))
    (map_compose_n n G H K forward_endpoint_new
       forward_observation_package_map)

def BackwardEndpointReplacementState : Type ≔ sig (
  r : BackwardBoundary,
  v0 : BackwardFibre (r .s0),
  v1 : BackwardFibre (r .s1) )

def BackwardEndpointReplacementFamily : Family ≔ (
  base ≔ BackwardEndpointReplacementState,
  fibre ≔ p ↦ BackwardBoundaryFibre (p .r))

def backward_endpoint_old
  : FamMap BackwardEndpointReplacementFamily
      (boundary_family BackwardFamily)
  ≔ (
  base ≔ p ↦ (
    s0 ≔ p .r .s0,
    s1 ≔ p .r .s1,
    s2 ≔ p .r .s2,
    z0 ≔ p .r .z0,
    z1 ≔ p .r .z1),
  fibre ≔ p w ↦ w)

def backward_endpoint_new
  : FamMap BackwardEndpointReplacementFamily
      (boundary_family BackwardFamily)
  ≔ (
  base ≔ p ↦ (
    s0 ≔ p .r .s0,
    s1 ≔ p .r .s1,
    s2 ≔ p .r .s2,
    z0 ≔ p .v0,
    z1 ≔ p .v1),
  fibre ≔ p w ↦ backward_replace (p .r) w (p .v0) (p .v1))

def backward_observation_package_map
  : FamMap (boundary_family BackwardFamily)
      (ObservationPackage BackwardFamily)
  ≔ (
  base ≔ r ↦ backward_observation_rep .base (backward_boundary_of_base r),
  fibre ≔ r w ↦
    backward_observation_rep
      .fibre (backward_boundary_of_base r)
      .fro (backward_observations (backward_boundary_of_base r) w))

def backward_endpoint_observations_law
  : eq
      (FamMap BackwardEndpointReplacementFamily
         (ObservationPackage BackwardFamily))
      (map_compose BackwardEndpointReplacementFamily
         (boundary_family BackwardFamily)
         (ObservationPackage BackwardFamily) backward_endpoint_old
         backward_observation_package_map)
      (map_compose BackwardEndpointReplacementFamily
         (boundary_family BackwardFamily)
         (ObservationPackage BackwardFamily) backward_endpoint_new
         backward_observation_package_map)
  ≔ rfl.

def backward_endpoint_replacement_n (n : Dim)
  : FamMap (boundary_n n BackwardEndpointReplacementFamily)
      (boundary_n n (boundary_family BackwardFamily))
  ≔ map_n n BackwardEndpointReplacementFamily
      (boundary_family BackwardFamily) backward_endpoint_new

{` Equality of the entire longitudinal map, not just pointwise equality
of a first projection. All additional boundary axes are retained. `}
def backward_endpoint_observations_n (n : Dim)
  : let G ≔ BackwardEndpointReplacementFamily in
    let H ≔ boundary_family BackwardFamily in
    let K ≔ ObservationPackage BackwardFamily in
    eq (FamMap (boundary_n n G) (boundary_n n K))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (map_n n G H backward_endpoint_old)
         (map_n n H K backward_observation_package_map))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (backward_endpoint_replacement_n n)
         (map_n n H K backward_observation_package_map))
  ≔
  let G ≔ BackwardEndpointReplacementFamily in
  let H ≔ boundary_family BackwardFamily in
  let K ≔ ObservationPackage BackwardFamily in
  let D ≔ FamMap (boundary_n n G) (boundary_n n K) in
  let u
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (map_n n G H backward_endpoint_old)
        (map_n n H K backward_observation_package_map) in
  let v
    ≔ map_n n G K
        (map_compose G H K backward_endpoint_old
           backward_observation_package_map) in
  let w
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (backward_endpoint_replacement_n n)
        (map_n n H K backward_observation_package_map) in
  eq.cat D u v w
    (eq.inv D v u
       (map_compose_n n G H K backward_endpoint_old
          backward_observation_package_map))
    (map_compose_n n G H K backward_endpoint_new
       backward_observation_package_map)

