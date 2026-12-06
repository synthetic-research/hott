import "../boundary/boundary_axes"
import "../boundary/compatible_sections"
import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../comparison/comparison_tower"
import "../comparison/observation_families"
import "../comparison/fresh_local_uniform"
import "../comparison/forward"
import "../comparison/backward"
import "../examples/forward_direction_fill"
import "../examples/backward_direction_fill"

def forward_boundary (r : ForwardBoundary) : BoundaryBase ForwardFamily ≔ (
  s0 ≔ r .s0,
  s1 ≔ r .s1,
  s2 ≔ r .s2,
  z0 ≔ r .z0,
  z1 ≔ r .z1)

def backward_boundary (r : BackwardBoundary) : BoundaryBase BackwardFamily
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1)

def forward_square_boundary (q : ForwardSquareState)
  : BoundaryBase (boundary_family ForwardFamily)
  ≔ (
  s0 ≔ forward_boundary (q .r0),
  s1 ≔ forward_boundary (q .r1),
  s2 ≔ rel forward_boundary (q .r2),
  z0 ≔ q .z0,
  z1 ≔ q .z1)

def backward_square_boundary (q : BackwardSquareState)
  : BoundaryBase (boundary_family BackwardFamily)
  ≔ (
  s0 ≔ backward_boundary (q .r0),
  s1 ≔ backward_boundary (q .r1),
  s2 ≔ rel backward_boundary (q .r2),
  z0 ≔ q .z0,
  z1 ≔ q .z1)

def forward_cube_base (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : Cell (BoundaryBase (boundary_family ForwardFamily))
  ≔ (
  lo ≔ forward_square_boundary q0,
  hi ≔ forward_square_boundary q1,
  mid ≔ rel forward_square_boundary q2)

def backward_cube_base (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : Cell (BoundaryBase (boundary_family BackwardFamily))
  ≔ (
  lo ≔ backward_square_boundary q0,
  hi ≔ backward_square_boundary q1,
  mid ≔ rel backward_square_boundary q2)

def forward_fresh_square_type (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : eq Type
      (BoundaryFibre (boundary_family CompatibleSectionFamily)
         (swap_boundary_base CompatibleSectionFamily
            (fresh_boundary (suc. (suc. zero.)) ForwardFamily
               CompatibleSectionFamily forward_cell_right
               (forward_cube_base q0 q1 q2))))
      (CompatibleSection⁽ᵖᵖ⁾
         (forward_right_at⁽ᵖᵖ⁾ (forward_cross_params q0 q1 q2))
         (forward_right_edge (forward_cross_y0 q0 q1 q2)
            (forward_cross_side_y0 q0 q1 q2))
         (forward_right_edge (forward_cross_y1 q0 q1 q2)
            (forward_cross_side_y1 q0 q1 q2))
         (forward_right_edge (forward_cross_x0 q0 q1 q2)
            (forward_cross_side_x0 q0 q1 q2))
         (forward_right_edge (forward_cross_x1 q0 q1 q2)
            (forward_cross_side_x1 q0 q1 q2)))
  ≔ rfl.

def backward_fresh_square_type (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : eq Type
      (BoundaryFibre (boundary_family CompatibleSectionFamily)
         (swap_boundary_base CompatibleSectionFamily
            (fresh_boundary (suc. (suc. zero.)) BackwardFamily
               CompatibleSectionFamily backward_cell_right
               (backward_cube_base q0 q1 q2))))
      (CompatibleSection⁽ᵖᵖ⁾
         (backward_right_at⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2))
         (backward_right_edge (backward_cross_y0 q0 q1 q2)
            (backward_cross_side_y0 q0 q1 q2))
         (backward_right_edge (backward_cross_y1 q0 q1 q2)
            (backward_cross_side_y1 q0 q1 q2))
         (backward_right_edge (backward_cross_x0 q0 q1 q2)
            (backward_cross_side_x0 q0 q1 q2))
         (backward_right_edge (backward_cross_x1 q0 q1 q2)
            (backward_cross_side_x1 q0 q1 q2)))
  ≔ rfl.
