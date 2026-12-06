import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/parameter_selection"
import "../boundary/fresh_input_pair"
import "comparison_tower"
import "forward"
import "backward"
import "fresh_child_uniform"
import "fresh_backward_alignment"
import "fresh_first_factor"
import "prescribed_comparisons"
import "comparison_decomposition"

{` The actual forward child takes two complete independent B grids.
No grid in the fresh direction between these two inputs is required. `}
def forward_endpoint_input (n : Dim)
  (x : Cell ((boundary_n n ForwardFamily) .base))
  (b : FreshEndpointGrids n ForwardFamily (s ↦ s .B) x)
  : FreshParam n ForwardFamily ForwardFreshInput x
  ≔ pack_fresh_endpoints n ForwardFamily (s ↦ s .B) x (b .fst) (b .snd)

def forward_endpoint_child (n : Dim)
  (x : Cell ((boundary_n n ForwardFamily) .base))
  (b : FreshEndpointGrids n ForwardFamily (s ↦ s .B) x)
  : (boundary_n n ForwardFamily) .base
  ≔ forward_fresh_child n x (forward_endpoint_input n x b)

def forward_endpoint_child_value (n : Dim) (f : FillAt n ForwardFamily)
  (x : Cell ((boundary_n n ForwardFamily) .base))
  (b : FreshEndpointGrids n ForwardFamily (s ↦ s .B) x)
  : (boundary_n n ForwardFamily) .fibre (forward_endpoint_child n x b)
  ≔ f (forward_endpoint_child n x b)

{` On the backward side both independent endpoint grids are recovered,
with the inverse-image choice commuting with the pairing operation. `}
def backward_endpoint_b (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  (b : FreshEndpointGrids n BackwardFamily (s ↦ s .B) x)
  : BackwardFreshB n x
  ≔ pack_fresh_endpoints n BackwardFamily (s ↦ s .B) x (b .fst) (b .snd)

def backward_endpoint_a (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  (a : FreshEndpointGrids n BackwardFamily (s ↦ s .A) x)
  : BackwardFreshA n x
  ≔ pack_fresh_endpoints n BackwardFamily (s ↦ s .A) x (a .fst) (a .snd)

def backward_endpoint_inverse (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  (b : FreshEndpointGrids n BackwardFamily (s ↦ s .B) x)
  : FreshEndpointGrids n BackwardFamily (s ↦ s .A) x
  ≔ (
  param_map_n n BackwardFamily (s ↦ s .B) (s ↦ s .A) (s b ↦ s .e .fro b)
    (x .lo) (b .fst),
  param_map_n n BackwardFamily (s ↦ s .B) (s ↦ s .A) (s b ↦ s .e .fro b)
    (x .hi) (b .snd))

def backward_endpoint_inverse_law (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  (b : FreshEndpointGrids n BackwardFamily (s ↦ s .B) x)
  : eq (BackwardFreshA n x)
      (backward_fresh_inverse n x (backward_endpoint_b n x b))
      (backward_endpoint_a n x (backward_endpoint_inverse n x b))
  ≔ pack_fresh_natural n BackwardFamily (s ↦ s .B) (s ↦ s .A)
      (s b ↦ s .e .fro b) x (b .fst) (b .snd)

{` The actual backward prescribed endpoint uses the specified B grid, not an
independently chosen inverse-image grid. The previous alignment carries
all dependent inverse paths and the equality of first observations. `}
def backward_prescribed_endpoint (n : Dim) (f : BackwardFirstFill n)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  (b : FreshEndpointGrids n BackwardFamily (s ↦ s .B) x)
  : BackwardPrescribedFirst n f
  ≔ backward_fresh_prescribed_first n f x (backward_endpoint_b n x b)

def backward_endpoint_code (n : Dim) (f : BackwardFirstFill n)
  (c : BackwardPathCompare n f)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  (b : FreshEndpointGrids n BackwardFamily (s ↦ s .B) x)
  : BackwardCodeAt n (backward_prescribed_endpoint n f x b .state)
      (backward_prescribed_endpoint n f x b .first)
  ≔ backward_prescribed_code n f c (backward_prescribed_endpoint n f x b)
