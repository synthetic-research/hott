import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/unital_replacement"
import "forward"
import "backward"
import "comparison_tower"
import "inner_criterion"
import "endpoint_replacement"

{` Isolate a genuinely zero-depth obligation for the existing
replacement algorithms. These are hypotheses, not inhabitants. `}
def ForwardReplacementUnit : Type
  ≔ (r : ForwardBoundary) (w : ForwardBoundaryFibre r)
    → eq (ForwardBoundaryFibre r) (forward_replace r w (r .z0) (r .z1)) w

def BackwardReplacementUnit : Type
  ≔ (r : BackwardBoundary) (w : BackwardBoundaryFibre r)
    → eq (BackwardBoundaryFibre r) (backward_replace r w (r .z0) (r .z1)) w

def forward_unital_replacement (u : ForwardReplacementUnit)
  : UnitalEndpointReplacement ForwardFamily
  ≔ (
  replace ≔ r w a b ↦
    forward_replace
      (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1) w a b,
  unit ≔ r w ↦
    u (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1) w)

def backward_unital_replacement (u : BackwardReplacementUnit)
  : UnitalEndpointReplacement BackwardFamily
  ≔ (
  replace ≔ r w a b ↦
    backward_replace
      (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1) w a b,
  unit ≔ r w ↦
    u (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1) w)

def forward_successor_from_unit (u : ForwardReplacementUnit) (n : Dim)
  : FillAt n ForwardFamily → FillAt (suc. n) ForwardFamily
  ≔ successor_from_unital n ForwardFamily (forward_unital_replacement u)

def backward_successor_from_unit (u : BackwardReplacementUnit) (n : Dim)
  : FillAt n BackwardFamily → FillAt (suc. n) BackwardFamily
  ≔ successor_from_unital n BackwardFamily (backward_unital_replacement u)

def comparison_fillers_from_units (u : ForwardReplacementUnit)
  (v : BackwardReplacementUnit)
  : ComparisonFillers
  ≔ (
  forward ≔
    all_fillers_from_unital ForwardFamily (forward_unital_replacement u)
      forward_centre,
  backward ≔
    all_fillers_from_unital BackwardFamily (backward_unital_replacement v)
      backward_centre)

def comparison_bisim_from_units (u : ForwardReplacementUnit)
  (v : BackwardReplacementUnit)
  : ComparisonBisimulation
  ≔ comparison_bisim_from_fillers (comparison_fillers_from_units u v)
