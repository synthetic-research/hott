import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../boundary/hereditary_inhabitance"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/section_lifts"
import "../boundary/fixed_endpoint_transport"
import "../comparison/comparison_tower"
import "../comparison/observation_families"
import "../comparison/forward"
import "../comparison/backward"
import "../comparison/tower_lifts"
import "../comparison/forward_observation_fixed_lifts"
import "../comparison/backward_observation_fixed_lifts"
import "../examples/lift_presentation_examples"

{` The freely chosen section still computes to the pointwise lift
at the centre. Only the relative witness uses FixedEndpointTransport. `}
def section_inner_right_law (G : Family) (l : LiftOps (G .base) (G .fibre))
  (h : FixedEndpointTransport G) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1)
  (t : (b : s1 .I) → Hereditary (SourceInput (s0 .I) (s1 .I) (s2 .I) b))
  (f : SectionValue G s0) (b : s1 .I)
  : eq (G .fibre (s1 .state b))
      (section_right_inner G l h s0 s1 s2 t f .fst b)
      (section_right_point G l s0 s1 s2 b (t b .centre)
         (f (t b .centre .fst)) .fst)
  ≔ rfl.

def section_inner_left_law (G : Family) (l : LiftOps (G .base) (G .fibre))
  (h : FixedEndpointTransport G) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1)
  (t : (a : s0 .I) → Hereditary (TargetInput (s0 .I) (s1 .I) (s2 .I) a))
  (g : SectionValue G s1) (a : s0 .I)
  : eq (G .fibre (s0 .state a))
      (section_left_inner G l h s0 s1 s2 t g .fst a)
      (section_left_point G l s0 s1 s2 a (t a .centre)
         (g (t a .centre .fst)) .fst)
  ≔ rfl.

{` Unconditional depth-zero observation lifts, using only the full
comparison bridge filler already constructed before the squares. `}
def forward_transport0 : FixedEndpointTransport ForwardFamily
  ≔ fixed_endpoint_transport_from_relative_fill ForwardFamily
      (r ↦
       fill_forward_boundary
         (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1))

def backward_transport0 : FixedEndpointTransport BackwardFamily
  ≔ fixed_endpoint_transport_from_relative_fill BackwardFamily
      (r ↦
       fill_backward_boundary
         (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1))

def forward_observation_lifts0
  : LiftOps (ForwardObservationFamily .base)
      (ForwardObservationFamily .fibre)
  ≔ forward_observation_lifts_from_fixed zero. forward_lifts0
      forward_transport0

def backward_observation_lifts0
  : LiftOps (BackwardObservationFamily .base)
      (BackwardObservationFamily .fibre)
  ≔ backward_observation_lifts_from_fixed zero. backward_lifts0
      backward_transport0
