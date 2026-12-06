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
import "cube_dimensions"
import "cube_seed_assembly"

def forward_cube_fresh_base (q0 q1 : ForwardCubeBoundary)
  (q2 : Br ForwardCubeBoundary q0 q1)
  : Cell ForwardCubeBoundary
  ≔ (lo ≔ q0, hi ≔ q1, mid ≔ q2)

def ForwardCubeRight : Type
  ≔ (x : Cell ForwardCubeBoundary)
    → (boundary_n cube_dimension_three CompatibleSectionFamily) .fibre
        (direct_fresh_boundary cube_dimension_three ForwardFamily
           CompatibleSectionFamily forward_cell_right x)

def ForwardCubeLeft : Type
  ≔ (x : Cell ForwardCubeBoundary)
    → (boundary_n cube_dimension_three CompatibleSectionFamily) .fibre
        (direct_fresh_boundary cube_dimension_three ForwardFamily
           CompatibleSectionFamily forward_cell_left x)

def forward_cube_direct_child (x : Cell ForwardCubeBoundary)
  (b : ParameterAt cube_dimension_three ForwardFamily (s ↦ s .B) (x .lo))
  (c : ParameterAt cube_dimension_three ForwardFamily (s ↦ s .B) (x .hi))
  : ForwardCubeBoundary
  ≔ direct_fresh_param_boundary cube_dimension_three ForwardFamily
      ForwardFamily ForwardFreshInput forward_child_map x
      (direct_pack_fresh_endpoints cube_dimension_three ForwardFamily
         (s ↦ s .B) x b c)

def forward_cube_recursive_first
  (f : FillAt cube_dimension_two ForwardFamily) (q : ForwardCubeBoundary)
  (right : ForwardCubeRight) (left : ForwardCubeLeft)
  : ForwardCubeFirst q
  ≔ [
| .trr.1 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .fst)⁽³¹²⁾) .trr.1 b.22
| .trl.1 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .fst)⁽³¹²⁾) .trl.1 b.22
| .liftr.1 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .fst)⁽³¹²⁾) .liftr.1 b.22
| .liftl.1 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .fst)⁽³¹²⁾) .liftl.1 b.22
| .id.1 ↦ b c ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .fst)⁽³¹²⁾) .id.1 b.22 c.22
| .trr.2 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .fst)⁽¹³²⁾) .trr.2 b.22
| .trl.2 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .fst)⁽¹³²⁾) .trl.2 b.22
| .liftr.2 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .fst)⁽¹³²⁾) .liftr.2 b.22
| .liftl.2 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .fst)⁽¹³²⁾) .liftl.2 b.22
| .id.2 ↦ b c ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .fst)⁽¹³²⁾) .id.2 b.22
      c.22
| .trr.3 ↦ b ⤇ (forward_cube_seed f q .fst) .trr.3 b.22
| .trl.3 ↦ b ⤇ (forward_cube_seed f q .fst) .trl.3 b.22
| .liftr.3 ↦ b ⤇ (forward_cube_seed f q .fst) .liftr.3 b.22
| .liftl.3 ↦ b ⤇ (forward_cube_seed f q .fst) .liftl.3 b.22
| .id.3 ↦ b c ⤇ (forward_cube_seed f q .fst) .id.3 b.22 c.22
| .trr.p ⤇ b ⤇
    (right.0 (forward_cube_fresh_base q.0 q.1 q.2) .obs b.222) .fst
| .trl.p ⤇ b ⤇
    (left.0 (forward_cube_fresh_base q.0 q.1 q.2) .obs b.222) .fst
| .liftr.p ⤇ b ⤇
    (right.0 (forward_cube_fresh_base q.0 q.1 q.2) .obs b.222) .snd
| .liftl.p ⤇ b ⤇
    (left.0 (forward_cube_fresh_base q.0 q.1 q.2) .obs b.222) .snd
| .id.p ⤇ b c ⤇
    forward_cube_recursive_first f.0
      (forward_cube_direct_child (forward_cube_fresh_base q.0 q.1 q.2)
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

def forward_cube_right : ForwardCubeRight
  ≔ direct_fresh_fill cube_dimension_three ForwardFamily
      CompatibleSectionFamily forward_cell_right
      (compatible_section_fill_n cube_dimension_three)

def forward_cube_left : ForwardCubeLeft
  ≔ direct_fresh_fill cube_dimension_three ForwardFamily
      CompatibleSectionFamily forward_cell_left
      (compatible_section_fill_n cube_dimension_three)

def forward_cube_first_from_square
  (f : FillAt cube_dimension_two ForwardFamily) (q : ForwardCubeBoundary)
  : ForwardCubeFirst q
  ≔ forward_cube_recursive_first f q forward_cube_right forward_cube_left
