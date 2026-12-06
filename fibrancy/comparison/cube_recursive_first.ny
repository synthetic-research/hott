import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/boundary_axes"
import "../boundary/fresh_boundary"
import "../boundary/direct_fresh_axes"
import "../boundary/direct_fresh_parameters"
import "../boundary/boundary_decoration"
import "fresh_child_uniform"
import "fresh_local_uniform"
import "observation_families"
import "comparison_tower"

def d2 : Dim ≔ suc. (suc. zero.)

def d3 : Dim ≔ suc. d2

def CubeBoundary : Type ≔ (boundary_n d3 ForwardFamily) .base

def SquareFirst (r : BoundaryBase (boundary_family ForwardFamily)) : Type
  ≔ Br (s ↦ Br isFibrant (s .s2 .B) (s .z0 .fst) (s .z1 .fst)) (r .s2)
      (r .z0 .fst) (r .z1 .fst)

def cube_first_type (q : CubeBoundary) : Type
  ≔ Br (r ↦ SquareFirst r) (q .s2) (q .z0 .fst) (q .z1 .fst)

def cube_swap12 (q : CubeBoundary) : CubeBoundary ≔ (
  s0 ≔ swap_boundary_base ForwardFamily (q .s0),
  s1 ≔ swap_boundary_base ForwardFamily (q .s1),
  s2 ≔ rel (swap_boundary_base ForwardFamily) (q .s2),
  z0 ≔ sym (q .z0),
  z1 ≔ sym (q .z1))

def cube_swap23 (q : CubeBoundary) : CubeBoundary
  ≔ swap_boundary_base (boundary_family ForwardFamily) q

def cube_seed (f : FillAt d2 ForwardFamily) (q : CubeBoundary)
  : Br ((boundary_n d2 ForwardFamily) .fibre) (q .s2) (f (q .s0))
      (f (q .s1))
  ≔ rel f (q .s2)

def cube_fresh_base (q0 q1 : CubeBoundary) (q2 : Br CubeBoundary q0 q1)
  : Cell CubeBoundary
  ≔ (lo ≔ q0, hi ≔ q1, mid ≔ q2)

def CubeRight : Type
  ≔ (x : Cell CubeBoundary)
    → (boundary_n d3 CompatibleSectionFamily) .fibre
        (direct_fresh_boundary d3 ForwardFamily CompatibleSectionFamily
           forward_cell_right x)

def CubeLeft : Type
  ≔ (x : Cell CubeBoundary)
    → (boundary_n d3 CompatibleSectionFamily) .fibre
        (direct_fresh_boundary d3 ForwardFamily CompatibleSectionFamily
           forward_cell_left x)

def cube_direct_child (x : Cell CubeBoundary)
  (b : ParameterAt d3 ForwardFamily (s ↦ s .B) (x .lo))
  (c : ParameterAt d3 ForwardFamily (s ↦ s .B) (x .hi))
  : CubeBoundary
  ≔ direct_fresh_param_boundary d3 ForwardFamily ForwardFamily
      ForwardFreshInput forward_child_map x
      (direct_pack_fresh_endpoints d3 ForwardFamily (s ↦ s .B) x b c)

def cube_recursive_first (f : FillAt d2 ForwardFamily) (q : CubeBoundary)
  (right : CubeRight) (left : CubeLeft)
  : cube_first_type q
  ≔ [
| .trr.1 ↦ b ⤇
    ((cube_seed f (cube_swap23 (cube_swap12 q)) .fst)⁽³¹²⁾) .trr.1 b.22
| .trl.1 ↦ b ⤇
    ((cube_seed f (cube_swap23 (cube_swap12 q)) .fst)⁽³¹²⁾) .trl.1 b.22
| .liftr.1 ↦ b ⤇
    ((cube_seed f (cube_swap23 (cube_swap12 q)) .fst)⁽³¹²⁾) .liftr.1 b.22
| .liftl.1 ↦ b ⤇
    ((cube_seed f (cube_swap23 (cube_swap12 q)) .fst)⁽³¹²⁾) .liftl.1 b.22
| .id.1 ↦ b c ⤇
    ((cube_seed f (cube_swap23 (cube_swap12 q)) .fst)⁽³¹²⁾) .id.1 b.22 c.22
| .trr.2 ↦ b ⤇ ((cube_seed f (cube_swap23 q) .fst)⁽¹³²⁾) .trr.2 b.22
| .trl.2 ↦ b ⤇ ((cube_seed f (cube_swap23 q) .fst)⁽¹³²⁾) .trl.2 b.22
| .liftr.2 ↦ b ⤇ ((cube_seed f (cube_swap23 q) .fst)⁽¹³²⁾) .liftr.2 b.22
| .liftl.2 ↦ b ⤇ ((cube_seed f (cube_swap23 q) .fst)⁽¹³²⁾) .liftl.2 b.22
| .id.2 ↦ b c ⤇ ((cube_seed f (cube_swap23 q) .fst)⁽¹³²⁾) .id.2 b.22 c.22
| .trr.3 ↦ b ⤇ (cube_seed f q .fst) .trr.3 b.22
| .trl.3 ↦ b ⤇ (cube_seed f q .fst) .trl.3 b.22
| .liftr.3 ↦ b ⤇ (cube_seed f q .fst) .liftr.3 b.22
| .liftl.3 ↦ b ⤇ (cube_seed f q .fst) .liftl.3 b.22
| .id.3 ↦ b c ⤇ (cube_seed f q .fst) .id.3 b.22 c.22
| .trr.p ⤇ b ⤇ (right.0 (cube_fresh_base q.0 q.1 q.2) .obs b.222) .fst
| .trl.p ⤇ b ⤇ (left.0 (cube_fresh_base q.0 q.1 q.2) .obs b.222) .fst
| .liftr.p ⤇ b ⤇ (right.0 (cube_fresh_base q.0 q.1 q.2) .obs b.222) .snd
| .liftl.p ⤇ b ⤇ (left.0 (cube_fresh_base q.0 q.1 q.2) .obs b.222) .snd
| .id.p ⤇ b c ⤇
    cube_recursive_first f.0
      (cube_direct_child (cube_fresh_base q.0 q.1 q.2)
         (((b.000, (b.100, b.200)),
           ((b.010, (b.110, b.210)), (b.020, (b.120, b.220)))),
          (((b.001, (b.101, b.201)),
            ((b.011, (b.111, b.211)), (b.021, (b.121, b.221)))),
           ((b.002, (b.102, b.202)),
            ((b.012, (b.112, b.212)), (b.022, (b.122, b.222))))))
         (((c.000, (c.100, c.200)),
           ((c.010, (c.110, c.210)), (c.020, (c.120, c.220)))),
          (((c.001, (c.101, c.201)),
            ((c.011, (c.111, c.211)), (c.021, (c.121, c.221)))),
           ((c.002, (c.102, c.202)),
            ((c.012, (c.112, c.212)), (c.022, (c.122, c.222))))))) right.0
      left.0]

def cube_right : CubeRight
  ≔ direct_fresh_fill d3 ForwardFamily CompatibleSectionFamily
      forward_cell_right (compatible_section_fill_n d3)

def cube_left : CubeLeft
  ≔ direct_fresh_fill d3 ForwardFamily CompatibleSectionFamily
      forward_cell_left (compatible_section_fill_n d3)

def forward_cube_first_from_square (f : FillAt d2 ForwardFamily)
  (q : CubeBoundary)
  : cube_first_type q
  ≔ cube_recursive_first f q cube_right cube_left
