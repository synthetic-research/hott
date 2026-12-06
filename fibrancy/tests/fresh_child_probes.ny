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

def forward_fresh_child_square_type (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  (b00 : ForwardChildInput ((forward_cross_y0 q0 q1 q2) .r0))
  (b01 : ForwardChildInput ((forward_cross_y0 q0 q1 q2) .r1))
  (b10 : ForwardChildInput ((forward_cross_y1 q0 q1 q2) .r0))
  (b11 : ForwardChildInput ((forward_cross_y1 q0 q1 q2) .r1))
  (b02 : Br ForwardChildInput ((forward_cross_y0 q0 q1 q2) .r2) b00 b01)
  (b12 : Br ForwardChildInput ((forward_cross_y1 q0 q1 q2) .r2) b10 b11)
  (b20 : Br ForwardChildInput ((forward_cross_x0 q0 q1 q2) .r2) b00 b10)
  (b21 : Br ForwardChildInput ((forward_cross_x1 q0 q1 q2) .r2) b01 b11)
  (b22 : ForwardSpecInput⁽ᵖᵖ⁾ (forward_cross_params q0 q1 q2) b02 b12 b20
           b21)
  : eq (BoundaryBase (boundary_family ForwardFamily))
      (forward_fresh_child (suc. (suc. zero.)) (forward_cube_base q0 q1 q2)
         ((b00, (b01, b02)), ((b10, (b11, b12)), (b20, (b21, sym b22)))))
      (forward_square_boundary
         (forward_cross_child q0 q1 q2 b00 b01 b10 b11 b02 b12 b20 b21 b22))
  ≔ rfl.

def backward_fresh_child_square_type (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  (d00 : BackwardChoice
           (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r0)))
  (d01 : BackwardChoice
           (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r1)))
  (d10 : BackwardChoice
           (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r0)))
  (d11 : BackwardChoice
           (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r1)))
  (d02 : Br BackwardChoice
           (rel backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r2))
           d00 d01)
  (d12 : Br BackwardChoice
           (rel backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r2))
           d10 d11)
  (d20 : Br BackwardChoice
           (rel backward_forget_boundary ((backward_cross_x0 q0 q1 q2) .r2))
           d00 d10)
  (d21 : Br BackwardChoice
           (rel backward_forget_boundary ((backward_cross_x1 q0 q1 q2) .r2))
           d01 d11)
  (d22 : BackwardChoice⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2) d02 d12 d20
           d21)
  : eq (BoundaryBase (boundary_family BackwardFamily))
      (backward_fresh_child (suc. (suc. zero.))
         (backward_cube_base q0 q1 q2)
         ((d00, (d01, d02)), ((d10, (d11, d12)), (d20, (d21, sym d22)))))
      (backward_square_boundary
         (backward_cross_child_at q0 q1 q2 d00 d01 d10 d11 d02 d12 d20 d21
            d22))
  ≔ rfl.
