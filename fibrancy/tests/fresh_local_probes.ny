import "boundary_axes"
import "generic_local"
import "outer_fragment"
import "contraction"
import "transfer"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "fresh_boundary"
import "comparison_tower"
import "comparison_steps_uniform"
import "fresh_local_uniform"
import "fibre_step"
import "backward_step"
import "direction_fill"
import "back_direction_fill"

def forward_boundary (r : RelativeState) : BoundaryBase ForwardFamily ≔ (
  s0 ≔ r .s0,
  s1 ≔ r .s1,
  s2 ≔ r .s2,
  z0 ≔ r .z0,
  z1 ≔ r .z1)

def backward_boundary (r : BackRelativeState) : BoundaryBase BackwardFamily
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1)

def forward_square_boundary (q : SquareState)
  : BoundaryBase (boundary_family ForwardFamily)
  ≔ (
  s0 ≔ forward_boundary (q .r0),
  s1 ≔ forward_boundary (q .r1),
  s2 ≔ rel forward_boundary (q .r2),
  z0 ≔ q .z0,
  z1 ≔ q .z1)

def backward_square_boundary (q : BackSquareState)
  : BoundaryBase (boundary_family BackwardFamily)
  ≔ (
  s0 ≔ backward_boundary (q .r0),
  s1 ≔ backward_boundary (q .r1),
  s2 ≔ rel backward_boundary (q .r2),
  z0 ≔ q .z0,
  z1 ≔ q .z1)

def forward_cube_base (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : Cell (BoundaryBase (boundary_family ForwardFamily))
  ≔ (
  lo ≔ forward_square_boundary q0,
  hi ≔ forward_square_boundary q1,
  mid ≔ rel forward_square_boundary q2)

def backward_cube_base (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1)
  : Cell (BoundaryBase (boundary_family BackwardFamily))
  ≔ (
  lo ≔ backward_square_boundary q0,
  hi ≔ backward_square_boundary q1,
  mid ≔ rel backward_square_boundary q2)

def forward_fresh_square_type (q0 q1 : SquareState)
  (q2 : Br SquareState q0 q1)
  : eq Type
      (BoundaryFibre (boundary_family ActualFamily)
         (swap_boundary_base ActualFamily
            (fresh_boundary (suc. (suc. zero.)) ForwardFamily ActualFamily
               forward_cell_right (forward_cube_base q0 q1 q2))))
      (Actual⁽ᵖᵖ⁾ (right_at⁽ᵖᵖ⁾ (cross_params q0 q1 q2))
         (right_edge (cross_y0 q0 q1 q2) (cross_side_y0 q0 q1 q2))
         (right_edge (cross_y1 q0 q1 q2) (cross_side_y1 q0 q1 q2))
         (right_edge (cross_x0 q0 q1 q2) (cross_side_x0 q0 q1 q2))
         (right_edge (cross_x1 q0 q1 q2) (cross_side_x1 q0 q1 q2)))
  ≔ rfl.

def backward_fresh_square_type (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1)
  : eq Type
      (BoundaryFibre (boundary_family ActualFamily)
         (swap_boundary_base ActualFamily
            (fresh_boundary (suc. (suc. zero.)) BackwardFamily ActualFamily
               backward_cell_right (backward_cube_base q0 q1 q2))))
      (Actual⁽ᵖᵖ⁾ (back_right_at⁽ᵖᵖ⁾ (back_cross_params q0 q1 q2))
         (back_right_edge (back_cross_y0 q0 q1 q2)
            (back_cross_side_y0 q0 q1 q2))
         (back_right_edge (back_cross_y1 q0 q1 q2)
            (back_cross_side_y1 q0 q1 q2))
         (back_right_edge (back_cross_x0 q0 q1 q2)
            (back_cross_side_x0 q0 q1 q2))
         (back_right_edge (back_cross_x1 q0 q1 q2)
            (back_cross_side_x1 q0 q1 q2)))
  ≔ rfl.
