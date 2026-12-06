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
def forward_cell_right : FamMap (CompleteFamily ForwardFamily) ActualFamily
  ≔ (
  base ≔ x ↦ spec_right (x .lo) (x .hi) (x .mid),
  fibre ≔ x z ↦
    actual_right (x .lo) (x .hi) (x .mid) (z .fst) (z .snd .fst)
      (z .snd .snd))

def forward_cell_left : FamMap (CompleteFamily ForwardFamily) ActualFamily
  ≔ (
  base ≔ x ↦ spec_left (x .lo) (x .hi) (x .mid),
  fibre ≔ x z ↦
    actual_left (x .lo) (x .hi) (x .mid) (z .fst) (z .snd .fst)
      (z .snd .snd))

def backward_cell_right
  : FamMap (CompleteFamily BackwardFamily) ActualFamily
  ≔ (
  base ≔ x ↦ back_right_at (s0 ≔ x .lo, s1 ≔ x .hi, s2 ≔ x .mid),
  fibre ≔ x z ↦
    encode_back
      (s0 ≔ x .lo, s1 ≔ x .hi, s2 ≔ x .mid, z0 ≔ z .fst, z1 ≔ z .snd .fst)
      (z .snd .snd) .lr)

def backward_cell_left
  : FamMap (CompleteFamily BackwardFamily) ActualFamily
  ≔ (
  base ≔ x ↦ back_left_at (s0 ≔ x .lo, s1 ≔ x .hi, s2 ≔ x .mid),
  fibre ≔ x z ↦
    encode_back
      (s0 ≔ x .lo, s1 ≔ x .hi, s2 ≔ x .mid, z0 ≔ z .fst, z1 ≔ z .snd .fst)
      (z .snd .snd) .ll)

def forward_fresh_right (n : Dim)
  (x : Cell ((boundary_n n ForwardFamily) .base))
  : (boundary_n n ActualFamily) .fibre
      (fresh_boundary n ForwardFamily ActualFamily forward_cell_right x)
  ≔ fresh_fill n ForwardFamily ActualFamily forward_cell_right
      (actual_fill_n n) x

def forward_fresh_left (n : Dim)
  (x : Cell ((boundary_n n ForwardFamily) .base))
  : (boundary_n n ActualFamily) .fibre
      (fresh_boundary n ForwardFamily ActualFamily forward_cell_left x)
  ≔ fresh_fill n ForwardFamily ActualFamily forward_cell_left
      (actual_fill_n n) x

def backward_fresh_right (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  : (boundary_n n ActualFamily) .fibre
      (fresh_boundary n BackwardFamily ActualFamily backward_cell_right x)
  ≔ fresh_fill n BackwardFamily ActualFamily backward_cell_right
      (actual_fill_n n) x

def backward_fresh_left (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  : (boundary_n n ActualFamily) .fibre
      (fresh_boundary n BackwardFamily ActualFamily backward_cell_left x)
  ≔ fresh_fill n BackwardFamily ActualFamily backward_cell_left
      (actual_fill_n n) x
