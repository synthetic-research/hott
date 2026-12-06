import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "backward_specs"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "comparison_tower"
import "observation_families"
import "forward"
import "backward"
import "../examples/backward_direction_fill"

{` All four local observation maps are defined on a complete fresh cell;
their bases ignore the unknown endpoint and interior fillers. `}
def forward_cell_right
  : FamMap (CompleteFamily ForwardFamily) CompatibleSectionFamily
  ≔ (
  base ≔ x ↦ bridge_right_spec (x .lo) (x .hi) (x .mid),
  fibre ≔ x z ↦
    bridge_right_section (x .lo) (x .hi) (x .mid) (z .fst) (z .snd .fst)
      (z .snd .snd))

def forward_cell_left
  : FamMap (CompleteFamily ForwardFamily) CompatibleSectionFamily
  ≔ (
  base ≔ x ↦ bridge_left_spec (x .lo) (x .hi) (x .mid),
  fibre ≔ x z ↦
    bridge_left_section (x .lo) (x .hi) (x .mid) (z .fst) (z .snd .fst)
      (z .snd .snd))

def backward_cell_right
  : FamMap (CompleteFamily BackwardFamily) CompatibleSectionFamily
  ≔ (
  base ≔ x ↦ backward_right_at (s0 ≔ x .lo, s1 ≔ x .hi, s2 ≔ x .mid),
  fibre ≔ x z ↦
    backward_observations
      (s0 ≔ x .lo, s1 ≔ x .hi, s2 ≔ x .mid, z0 ≔ z .fst, z1 ≔ z .snd .fst)
      (z .snd .snd) .right)

def backward_cell_left
  : FamMap (CompleteFamily BackwardFamily) CompatibleSectionFamily
  ≔ (
  base ≔ x ↦ backward_left_at (s0 ≔ x .lo, s1 ≔ x .hi, s2 ≔ x .mid),
  fibre ≔ x z ↦
    backward_observations
      (s0 ≔ x .lo, s1 ≔ x .hi, s2 ≔ x .mid, z0 ≔ z .fst, z1 ≔ z .snd .fst)
      (z .snd .snd) .left)

def forward_fresh_right (n : Dim)
  (x : Cell ((boundary_n n ForwardFamily) .base))
  : (boundary_n n CompatibleSectionFamily) .fibre
      (fresh_boundary n ForwardFamily CompatibleSectionFamily
         forward_cell_right x)
  ≔ fresh_fill n ForwardFamily CompatibleSectionFamily forward_cell_right
      (compatible_section_fill_n n) x

def forward_fresh_left (n : Dim)
  (x : Cell ((boundary_n n ForwardFamily) .base))
  : (boundary_n n CompatibleSectionFamily) .fibre
      (fresh_boundary n ForwardFamily CompatibleSectionFamily
         forward_cell_left x)
  ≔ fresh_fill n ForwardFamily CompatibleSectionFamily forward_cell_left
      (compatible_section_fill_n n) x

def backward_fresh_right (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  : (boundary_n n CompatibleSectionFamily) .fibre
      (fresh_boundary n BackwardFamily CompatibleSectionFamily
         backward_cell_right x)
  ≔ fresh_fill n BackwardFamily CompatibleSectionFamily backward_cell_right
      (compatible_section_fill_n n) x

def backward_fresh_left (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  : (boundary_n n CompatibleSectionFamily) .fibre
      (fresh_boundary n BackwardFamily CompatibleSectionFamily
         backward_cell_left x)
  ≔ fresh_fill n BackwardFamily CompatibleSectionFamily backward_cell_left
      (compatible_section_fill_n n) x
