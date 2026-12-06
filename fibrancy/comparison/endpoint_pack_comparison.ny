import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/parameter_factor"
import "../boundary/product_boundary"
import "../boundary/endpoint_pack"
import "../boundary/prescribed_endpoints"
import "comparison_tower"
import "observation_families"
import "endpoint_replacement_tower"

{` The generic packer supplies the exact XXVIII patch domain. `}
def forward_pack_adapter
  : FamMap (EndpointReplacement ForwardFamily)
      ForwardEndpointReplacementFamily
  ≔ (
  base ≔ p ↦ (
    r ≔ forward_boundary_of_base (p .fst),
    v0 ≔ p .snd .fst,
    v1 ≔ p .snd .snd),
  fibre ≔ p w ↦ w)

def backward_pack_adapter
  : FamMap (EndpointReplacement BackwardFamily)
      BackwardEndpointReplacementFamily
  ≔ (
  base ≔ p ↦ (
    r ≔ backward_boundary_of_base (p .fst),
    v0 ≔ p .snd .fst,
    v1 ≔ p .snd .snd),
  fibre ≔ p w ↦ w)

def forward_packed_replace
  : FamMap (EndpointReplacement ForwardFamily)
      (boundary_family ForwardFamily)
  ≔ map_compose (EndpointReplacement ForwardFamily)
      ForwardEndpointReplacementFamily (boundary_family ForwardFamily)
      forward_pack_adapter forward_endpoint_new

def forward_packed_replace_n (n : Dim)
  : FamMap (EndpointReplacementAt n ForwardFamily)
      (boundary_n n (boundary_family ForwardFamily))
  ≔ replacement_apply_n n (boundary_family ForwardFamily)
      (ProductFamily ForwardFamily ForwardFamily)
      (boundary_family ForwardFamily) (endpoint_pair ForwardFamily)
      forward_packed_replace

{` The output's distinguished endpoint projection is the independently
supplied new pair at exactly the old projected boundary. `}
def forward_packed_values_n (n : Dim)
  : let U ≔ boundary_family ForwardFamily in
    let V ≔ ProductFamily ForwardFamily ForwardFamily in
    let m ≔ endpoint_pair ForwardFamily in
    eq (FamMap (EndpointReplacementAt n ForwardFamily) (boundary_n n V))
      (map_compose (EndpointReplacementAt n ForwardFamily) (boundary_n n U)
         (boundary_n n V) (forward_packed_replace_n n) (map_n n U V m))
      (replacement_new (boundary_n n U) (boundary_n n V) (map_n n U V m))
  ≔ replacement_apply_new_n n (boundary_family ForwardFamily)
      (ProductFamily ForwardFamily ForwardFamily)
      (endpoint_pair ForwardFamily) forward_packed_replace rfl.

{` Preserve the old complete longitudinal package, not only its first
projection. At positive depth other sides may be rebuilt. `}
def forward_packed_observations_n (n : Dim)
  : let U ≔ boundary_family ForwardFamily in
    let V ≔ ProductFamily ForwardFamily ForwardFamily in
    let K ≔ ObservationPackage ForwardFamily in
    let m ≔ endpoint_pair ForwardFamily in
    let W ≔ EndpointReplacementAt n ForwardFamily in
    eq (FamMap W (boundary_n n K))
      (map_compose W (boundary_n n U) (boundary_n n K)
         (forward_packed_replace_n n)
         (map_n n U K forward_observation_package_map))
      (map_compose W (boundary_n n U) (boundary_n n K)
         (replacement_old (boundary_n n U) (boundary_n n V) (map_n n U V m))
         (map_n n U K forward_observation_package_map))
  ≔ replacement_apply_preserves_n n (boundary_family ForwardFamily)
      (ProductFamily ForwardFamily ForwardFamily)
      (ObservationPackage ForwardFamily) (endpoint_pair ForwardFamily)
      forward_packed_replace forward_observation_package_map rfl.

def backward_packed_replace
  : FamMap (EndpointReplacement BackwardFamily)
      (boundary_family BackwardFamily)
  ≔ map_compose (EndpointReplacement BackwardFamily)
      BackwardEndpointReplacementFamily (boundary_family BackwardFamily)
      backward_pack_adapter backward_endpoint_new

def backward_packed_replace_n (n : Dim)
  : FamMap (EndpointReplacementAt n BackwardFamily)
      (boundary_n n (boundary_family BackwardFamily))
  ≔ replacement_apply_n n (boundary_family BackwardFamily)
      (ProductFamily BackwardFamily BackwardFamily)
      (boundary_family BackwardFamily) (endpoint_pair BackwardFamily)
      backward_packed_replace

{` The output's distinguished endpoint projection is the independently
supplied new pair at exactly the old projected boundary. `}
def backward_packed_values_n (n : Dim)
  : let U ≔ boundary_family BackwardFamily in
    let V ≔ ProductFamily BackwardFamily BackwardFamily in
    let m ≔ endpoint_pair BackwardFamily in
    eq (FamMap (EndpointReplacementAt n BackwardFamily) (boundary_n n V))
      (map_compose (EndpointReplacementAt n BackwardFamily)
         (boundary_n n U) (boundary_n n V) (backward_packed_replace_n n)
         (map_n n U V m))
      (replacement_new (boundary_n n U) (boundary_n n V) (map_n n U V m))
  ≔ replacement_apply_new_n n (boundary_family BackwardFamily)
      (ProductFamily BackwardFamily BackwardFamily)
      (endpoint_pair BackwardFamily) backward_packed_replace rfl.

{` Preserve the old complete longitudinal package, not only its first
projection. At positive depth other sides may be rebuilt. `}
def backward_packed_observations_n (n : Dim)
  : let U ≔ boundary_family BackwardFamily in
    let V ≔ ProductFamily BackwardFamily BackwardFamily in
    let K ≔ ObservationPackage BackwardFamily in
    let m ≔ endpoint_pair BackwardFamily in
    let W ≔ EndpointReplacementAt n BackwardFamily in
    eq (FamMap W (boundary_n n K))
      (map_compose W (boundary_n n U) (boundary_n n K)
         (backward_packed_replace_n n)
         (map_n n U K backward_observation_package_map))
      (map_compose W (boundary_n n U) (boundary_n n K)
         (replacement_old (boundary_n n U) (boundary_n n V) (map_n n U V m))
         (map_n n U K backward_observation_package_map))
  ≔ replacement_apply_preserves_n n (boundary_family BackwardFamily)
      (ProductFamily BackwardFamily BackwardFamily)
      (ObservationPackage BackwardFamily) (endpoint_pair BackwardFamily)
      backward_packed_replace backward_observation_package_map rfl.

{` The other two sides are the images under the endpoint patch with
unchanged endpoints, not silently identified with the original sides. `}
def forward_packed_bridge_sides
  (r : BoundaryBase (boundary_family ForwardFamily))
  (v : BoundaryFibre (ProductFamily ForwardFamily ForwardFamily)
         ((map_boundary (boundary_family ForwardFamily)
             (ProductFamily ForwardFamily ForwardFamily)
             (endpoint_pair ForwardFamily)) .base r))
  : eq (BoundaryBase (boundary_family ForwardFamily))
      (forward_packed_replace_n (suc. zero.) .base (r, v))
      (s0 ≔ r .s0,
       s1 ≔ r .s1,
       s2 ≔ (
         s0 ≔ r .s2 .s0,
         s1 ≔ r .s2 .s1,
         s2 ≔ r .s2 .s2,
         z0 ≔ v .fst,
         z1 ≔ v .snd),
       z0 ≔
         forward_packed_replace .fibre (r .s0, (r .s0 .z0, r .s0 .z1))
           (r .z0),
       z1 ≔
         forward_packed_replace .fibre (r .s1, (r .s1 .z0, r .s1 .z1))
           (r .z1))
  ≔ rfl.

{` The other two sides are the images under the endpoint patch with
unchanged endpoints, not silently identified with the original sides. `}
def backward_packed_bridge_sides
  (r : BoundaryBase (boundary_family BackwardFamily))
  (v : BoundaryFibre (ProductFamily BackwardFamily BackwardFamily)
         ((map_boundary (boundary_family BackwardFamily)
             (ProductFamily BackwardFamily BackwardFamily)
             (endpoint_pair BackwardFamily)) .base r))
  : eq (BoundaryBase (boundary_family BackwardFamily))
      (backward_packed_replace_n (suc. zero.) .base (r, v))
      (s0 ≔ r .s0,
       s1 ≔ r .s1,
       s2 ≔ (
         s0 ≔ r .s2 .s0,
         s1 ≔ r .s2 .s1,
         s2 ≔ r .s2 .s2,
         z0 ≔ v .fst,
         z1 ≔ v .snd),
       z0 ≔
         backward_packed_replace .fibre (r .s0, (r .s0 .z0, r .s0 .z1))
           (r .z0),
       z1 ≔
         backward_packed_replace .fibre (r .s1, (r .s1 .z0, r .s1 .z1))
           (r .z1))
  ≔ rfl.

{` The actual one-sided request now accepts independently chosen
replacement endpoints at the original two depth-n states. Its returned
base bridge is chosen; the other comparison faces need not be fixed. `}
def forward_prescribed_replace (n : Dim)
  (r : BoundaryBase (boundary_n n ForwardFamily))
  (w : BoundaryFibre (boundary_n n ForwardFamily) r)
  (v0 : (boundary_n n ForwardFamily) .fibre (r .s0))
  (v1 : (boundary_n n ForwardFamily) .fibre (r .s1))
  : EndpointBridge (boundary_n n ForwardFamily) ((r .s0, r .s1), (v0, v1))
  ≔ bridge_with_prescribed_endpoints n ForwardFamily forward_packed_replace
      rfl. ((r, (v0, v1)), w)

{` The actual one-sided request now accepts independently chosen
replacement endpoints at the original two depth-n states. Its returned
base bridge is chosen; the other comparison faces need not be fixed. `}
def backward_prescribed_replace (n : Dim)
  (r : BoundaryBase (boundary_n n BackwardFamily))
  (w : BoundaryFibre (boundary_n n BackwardFamily) r)
  (v0 : (boundary_n n BackwardFamily) .fibre (r .s0))
  (v1 : (boundary_n n BackwardFamily) .fibre (r .s1))
  : EndpointBridge (boundary_n n BackwardFamily) ((r .s0, r .s1), (v0, v1))
  ≔ bridge_with_prescribed_endpoints n BackwardFamily
      backward_packed_replace rfl. ((r, (v0, v1)), w)
