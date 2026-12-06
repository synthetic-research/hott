import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_axes"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../comparison/comparison_tower"
import "../comparison/fresh_child_uniform"
import "fresh_local_probes"
import "../comparison/forward"
import "../comparison/backward"
import "../examples/forward_direction_fill"
import "../examples/backward_direction_fill"
import "../examples/backward_cross_child"

def forward_fresh_child_square_type (q0 q1 : SquareState)
  (q2 : Br SquareState q0 q1) (b00 : ChildInput ((cross_y0 q0 q1 q2) .r0))
  (b01 : ChildInput ((cross_y0 q0 q1 q2) .r1))
  (b10 : ChildInput ((cross_y1 q0 q1 q2) .r0))
  (b11 : ChildInput ((cross_y1 q0 q1 q2) .r1))
  (b02 : Br ChildInput ((cross_y0 q0 q1 q2) .r2) b00 b01)
  (b12 : Br ChildInput ((cross_y1 q0 q1 q2) .r2) b10 b11)
  (b20 : Br ChildInput ((cross_x0 q0 q1 q2) .r2) b00 b10)
  (b21 : Br ChildInput ((cross_x1 q0 q1 q2) .r2) b01 b11)
  (b22 : SpecInput⁽ᵖᵖ⁾ (cross_params q0 q1 q2) b02 b12 b20 b21)
  : eq (BoundaryBase (boundary_family ForwardFamily))
      (forward_fresh_child (suc. (suc. zero.)) (forward_cube_base q0 q1 q2)
         ((b00, (b01, b02)), ((b10, (b11, b12)), (b20, (b21, sym b22)))))
      (forward_square_boundary
         (cross_child q0 q1 q2 b00 b01 b10 b11 b02 b12 b20 b21 b22))
  ≔ rfl.

def backward_fresh_child_square_type (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1)
  (d00 : BackChoice (back_forget_boundary ((back_cross_y0 q0 q1 q2) .r0)))
  (d01 : BackChoice (back_forget_boundary ((back_cross_y0 q0 q1 q2) .r1)))
  (d10 : BackChoice (back_forget_boundary ((back_cross_y1 q0 q1 q2) .r0)))
  (d11 : BackChoice (back_forget_boundary ((back_cross_y1 q0 q1 q2) .r1)))
  (d02 : Br BackChoice
           (rel back_forget_boundary ((back_cross_y0 q0 q1 q2) .r2)) d00
           d01)
  (d12 : Br BackChoice
           (rel back_forget_boundary ((back_cross_y1 q0 q1 q2) .r2)) d10
           d11)
  (d20 : Br BackChoice
           (rel back_forget_boundary ((back_cross_x0 q0 q1 q2) .r2)) d00
           d10)
  (d21 : Br BackChoice
           (rel back_forget_boundary ((back_cross_x1 q0 q1 q2) .r2)) d01
           d11)
  (d22 : BackChoice⁽ᵖᵖ⁾ (back_cross_params q0 q1 q2) d02 d12 d20 d21)
  : eq (BoundaryBase (boundary_family BackwardFamily))
      (backward_fresh_child (suc. (suc. zero.))
         (backward_cube_base q0 q1 q2)
         ((d00, (d01, d02)), ((d10, (d11, d12)), (d20, (d21, sym d22)))))
      (backward_square_boundary
         (back_cross_child_at q0 q1 q2 d00 d01 d10 d11 d02 d12 d20 d21 d22))
  ≔ rfl.
