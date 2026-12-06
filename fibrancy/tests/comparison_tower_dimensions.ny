import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../comparison/backward_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../comparison/comparison_tower"
import "../comparison/forward"
import "../comparison/backward"
import "../examples/forward_direction_fill"
import "../examples/forward_square_fill"
import "../examples/backward_direction_fill"
import "../examples/backward_square_fill"

{` Explicit adapters preserve all boundary data. Narya's signature types
are nominal; the generic and historical state types need not convert. `}
def forward_relative (r : BoundaryBase ForwardFamily) : ForwardBoundary ≔ (
  s0 ≔ r .s0,
  s1 ≔ r .s1,
  s2 ≔ r .s2,
  z0 ≔ r .z0,
  z1 ≔ r .z1)

def backward_relative (r : BoundaryBase BackwardFamily) : BackwardBoundary
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1)

def forward_square_state (r : BoundaryBase (boundary_family ForwardFamily))
  : ForwardSquareState
  ≔ (
  r0 ≔ forward_relative (r .s0),
  r1 ≔ forward_relative (r .s1),
  r2 ≔ rel forward_relative (r .s2),
  z0 ≔ r .z0,
  z1 ≔ r .z1)

def backward_square_state
  (r : BoundaryBase (boundary_family BackwardFamily))
  : BackwardSquareState
  ≔ (
  r0 ≔ backward_relative (r .s0),
  r1 ≔ backward_relative (r .s1),
  r2 ≔ rel backward_relative (r .s2),
  z0 ≔ r .z0,
  z1 ≔ r .z1)

def forward_fill0
  : (s : (boundary_n zero. ForwardFamily) .base)
    → (boundary_n zero. ForwardFamily) .fibre s
  ≔ s ↦ (
  forward_transfer (s .A) (s .B) (s .e) (s .Af),
  forward_comparison (s .A) (s .B) (s .e) (s .Af))

def forward_fill1
  : (s : (boundary_n (suc. zero.) ForwardFamily) .base)
    → (boundary_n (suc. zero.) ForwardFamily) .fibre s
  ≔ s ↦ fill_forward_boundary (forward_relative s)

def forward_fill2
  : (s : (boundary_n (suc. (suc. zero.)) ForwardFamily) .base)
    → (boundary_n (suc. (suc. zero.)) ForwardFamily) .fibre s
  ≔ s ↦ fill_forward_square (forward_square_state s)

def backward_fill0
  : (s : (boundary_n zero. BackwardFamily) .base)
    → (boundary_n zero. BackwardFamily) .fibre s
  ≔ s ↦ (
  backward_transfer (s .A) (s .B) (s .e) (s .Bf),
  backward_comparison (s .A) (s .B) (s .e) (s .Bf))

def backward_fill1
  : (s : (boundary_n (suc. zero.) BackwardFamily) .base)
    → (boundary_n (suc. zero.) BackwardFamily) .fibre s
  ≔ s ↦ fill_backward_boundary (backward_relative s)

def backward_fill2
  : (s : (boundary_n (suc. (suc. zero.)) BackwardFamily) .base)
    → (boundary_n (suc. (suc. zero.)) BackwardFamily) .fibre s
  ≔ s ↦ fill_backward_square (backward_square_state s)
