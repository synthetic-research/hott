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
import "../foundations/bridge_equivalence"
import "../foundations/dependent_equality"
import "../boundary/compatible_sections"
import "forward_specs"
import "abstract_backward_family"
import "abstract_backward_grid"
import "../boundary/parameter_selection"
import "cube_dimensions"

def AbstractBackwardCubeBoundary : Type
  ≔ (boundary_n cube_dimension_three AbstractBackwardFamily) .base

def AbstractBackwardCubeSquareFirst
  (r : BoundaryBase (boundary_family AbstractBackwardFamily))
  : Type
  ≔ Br (s ↦ Br isFibrant (s .s2 .A) (s .z0 .fst) (s .z1 .fst)) (r .s2)
      (r .z0 .fst) (r .z1 .fst)

def AbstractBackwardCubeFirst (q : AbstractBackwardCubeBoundary) : Type
  ≔ Br (r ↦ AbstractBackwardCubeSquareFirst r) (q .s2) (q .z0 .fst)
      (q .z1 .fst)

def abstract_backward_cube_swap12 (q : AbstractBackwardCubeBoundary)
  : AbstractBackwardCubeBoundary
  ≔ (
  s0 ≔ swap_boundary_base AbstractBackwardFamily (q .s0),
  s1 ≔ swap_boundary_base AbstractBackwardFamily (q .s1),
  s2 ≔ rel (swap_boundary_base AbstractBackwardFamily) (q .s2),
  z0 ≔ sym (q .z0),
  z1 ≔ sym (q .z1))

def abstract_backward_cube_swap23 (q : AbstractBackwardCubeBoundary)
  : AbstractBackwardCubeBoundary
  ≔ swap_boundary_base (boundary_family AbstractBackwardFamily) q

def abstract_backward_cube_seed
  (f : FillAt cube_dimension_two AbstractBackwardFamily)
  (q : AbstractBackwardCubeBoundary)
  : Br ((boundary_n cube_dimension_two AbstractBackwardFamily) .fibre)
      (q .s2) (f (q .s0)) (f (q .s1))
  ≔ rel f (q .s2)

def abstract_backward_cube_fresh_base
  (q0 q1 : AbstractBackwardCubeBoundary)
  (q2 : Br AbstractBackwardCubeBoundary q0 q1)
  : Cell AbstractBackwardCubeBoundary
  ≔ (lo ≔ q0, hi ≔ q1, mid ≔ q2)

def AbstractBackwardCubeRight : Type
  ≔ (x : Cell AbstractBackwardCubeBoundary)
    → (boundary_n cube_dimension_three CompatibleSectionFamily) .fibre
        (direct_fresh_boundary cube_dimension_three AbstractBackwardFamily
           CompatibleSectionFamily abstract_backward_right x)

def AbstractBackwardCubeLeft : Type
  ≔ (x : Cell AbstractBackwardCubeBoundary)
    → (boundary_n cube_dimension_three CompatibleSectionFamily) .fibre
        (direct_fresh_boundary cube_dimension_three AbstractBackwardFamily
           CompatibleSectionFamily abstract_backward_left x)

def abstract_backward_cube_direct_child_a
  (x : Cell AbstractBackwardCubeBoundary)
  (b : ParameterAt cube_dimension_three AbstractBackwardFamily (s ↦ s .A)
         (x .lo))
  (c : ParameterAt cube_dimension_three AbstractBackwardFamily (s ↦ s .A)
         (x .hi))
  : AbstractBackwardGridA cube_dimension_three x
  ≔ direct_pack_fresh_endpoints cube_dimension_three AbstractBackwardFamily
      (s ↦ s .A) x b c

def abstract_backward_cube_direct_child_b
  (x : Cell AbstractBackwardCubeBoundary)
  (b : ParameterAt cube_dimension_three AbstractBackwardFamily (s ↦ s .B)
         (x .lo))
  (c : ParameterAt cube_dimension_three AbstractBackwardFamily (s ↦ s .B)
         (x .hi))
  : AbstractBackwardGridB cube_dimension_three x
  ≔ direct_pack_fresh_endpoints cube_dimension_three AbstractBackwardFamily
      (s ↦ s .B) x b c

def abstract_backward_cube_direct_child
  (x : Cell AbstractBackwardCubeBoundary)
  (a : AbstractBackwardGridA cube_dimension_three x)
  : AbstractBackwardCubeBoundary
  ≔ abstract_backward_grid_child cube_dimension_three x a
      (abstract_backward_grid_selected cube_dimension_three x a)

def abstract_backward_cube_recursive_first
  (f : FillAt cube_dimension_two AbstractBackwardFamily)
  (q : AbstractBackwardCubeBoundary) (right : AbstractBackwardCubeRight)
  (left : AbstractBackwardCubeLeft)
  : AbstractBackwardCubeFirst q
  ≔ [
| .trr.1 ↦ b ⤇
    ((abstract_backward_cube_seed f
        (abstract_backward_cube_swap23 (abstract_backward_cube_swap12 q))
        .fst)⁽³¹²⁾) .trr.1 b.22
| .trl.1 ↦ b ⤇
    ((abstract_backward_cube_seed f
        (abstract_backward_cube_swap23 (abstract_backward_cube_swap12 q))
        .fst)⁽³¹²⁾) .trl.1 b.22
| .liftr.1 ↦ b ⤇
    ((abstract_backward_cube_seed f
        (abstract_backward_cube_swap23 (abstract_backward_cube_swap12 q))
        .fst)⁽³¹²⁾) .liftr.1 b.22
| .liftl.1 ↦ b ⤇
    ((abstract_backward_cube_seed f
        (abstract_backward_cube_swap23 (abstract_backward_cube_swap12 q))
        .fst)⁽³¹²⁾) .liftl.1 b.22
| .id.1 ↦ b c ⤇
    ((abstract_backward_cube_seed f
        (abstract_backward_cube_swap23 (abstract_backward_cube_swap12 q))
        .fst)⁽³¹²⁾) .id.1 b.22 c.22
| .trr.2 ↦ b ⤇
    ((abstract_backward_cube_seed f (abstract_backward_cube_swap23 q) .fst)⁽¹³²⁾)
      .trr.2 b.22
| .trl.2 ↦ b ⤇
    ((abstract_backward_cube_seed f (abstract_backward_cube_swap23 q) .fst)⁽¹³²⁾)
      .trl.2 b.22
| .liftr.2 ↦ b ⤇
    ((abstract_backward_cube_seed f (abstract_backward_cube_swap23 q) .fst)⁽¹³²⁾)
      .liftr.2 b.22
| .liftl.2 ↦ b ⤇
    ((abstract_backward_cube_seed f (abstract_backward_cube_swap23 q) .fst)⁽¹³²⁾)
      .liftl.2 b.22
| .id.2 ↦ b c ⤇
    ((abstract_backward_cube_seed f (abstract_backward_cube_swap23 q) .fst)⁽¹³²⁾)
      .id.2 b.22 c.22
| .trr.3 ↦ b ⤇ (abstract_backward_cube_seed f q .fst) .trr.3 b.22
| .trl.3 ↦ b ⤇ (abstract_backward_cube_seed f q .fst) .trl.3 b.22
| .liftr.3 ↦ b ⤇ (abstract_backward_cube_seed f q .fst) .liftr.3 b.22
| .liftl.3 ↦ b ⤇ (abstract_backward_cube_seed f q .fst) .liftl.3 b.22
| .id.3 ↦ b c ⤇ (abstract_backward_cube_seed f q .fst) .id.3 b.22 c.22
| .trr.p ⤇ b ⤇
    (right.0 (abstract_backward_cube_fresh_base q.0 q.1 q.2) .obs b.222)
      .fst
| .trl.p ⤇ b ⤇
    (left.0 (abstract_backward_cube_fresh_base q.0 q.1 q.2) .obs b.222)
      .fst
| .liftr.p ⤇ b ⤇
    (right.0 (abstract_backward_cube_fresh_base q.0 q.1 q.2) .obs b.222)
      .snd
| .liftl.p ⤇ b ⤇
    (left.0 (abstract_backward_cube_fresh_base q.0 q.1 q.2) .obs b.222)
      .snd
| .id.p ⤇ b c ⤇
    abstract_backward_cube_recursive_first f.0
      (abstract_backward_cube_direct_child
         (abstract_backward_cube_fresh_base q.0 q.1 q.2)
         (abstract_backward_cube_direct_child_a
            (abstract_backward_cube_fresh_base q.0 q.1 q.2)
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
               ((c.012, (c.112, c.212)), (c.022, (c.122, c.222))))))))
      right.0 left.0]

def AbstractBackwardCubeRelativeCode
  (r : BoundaryBase AbstractBackwardFamily)
  (v : Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst))
  : Type
  ≔ Br FibrancyComparisonWithBridgeEquiv (r .s2 .N) (r .s2 .A) (r .s2 .B)
      (r .s2 .e) v (r .s2 .Bf) (r .z0 .snd) (r .z1 .snd)

def AbstractBackwardCubeSquareCode
  (r : BoundaryBase (boundary_family AbstractBackwardFamily))
  (v : AbstractBackwardCubeSquareFirst r)
  : Type
  ≔ rel AbstractBackwardCubeRelativeCode (r .s2) v (r .z0 .snd)
      (r .z1 .snd)

def AbstractBackwardCubeCode (q : AbstractBackwardCubeBoundary)
  (v : AbstractBackwardCubeFirst q)
  : Type
  ≔ rel AbstractBackwardCubeSquareCode (q .s2) v (q .z0 .snd) (q .z1 .snd)

def AbstractBackwardCubeFibre (q : AbstractBackwardCubeBoundary) : Type
  ≔ (boundary_n cube_dimension_three AbstractBackwardFamily) .fibre q

def abstract_backward_cube_recursive_code_at
  (f : FillAt cube_dimension_two AbstractBackwardFamily)
  (q : AbstractBackwardCubeBoundary) (right : AbstractBackwardCubeRight)
  (left : AbstractBackwardCubeLeft) (v : AbstractBackwardCubeFirst q)
  (h : eq (AbstractBackwardCubeFirst q)
         (abstract_backward_cube_recursive_first f q right left) v)
  : AbstractBackwardCubeCode q v
  ≔ match h [
| rfl. ↦ [
  | .trr.1 ↦ a ⤇
      ((abstract_backward_cube_seed f
          (abstract_backward_cube_swap23 (abstract_backward_cube_swap12 q))
          .snd)⁽³¹²⁾) .trr.1 a.22
  | .trl.1 ↦ a ⤇
      ((abstract_backward_cube_seed f
          (abstract_backward_cube_swap23 (abstract_backward_cube_swap12 q))
          .snd)⁽³¹²⁾) .trl.1 a.22
  | .liftr.1 ↦ a ⤇
      ((abstract_backward_cube_seed f
          (abstract_backward_cube_swap23 (abstract_backward_cube_swap12 q))
          .snd)⁽³¹²⁾) .liftr.1 a.22
  | .liftl.1 ↦ a ⤇
      ((abstract_backward_cube_seed f
          (abstract_backward_cube_swap23 (abstract_backward_cube_swap12 q))
          .snd)⁽³¹²⁾) .liftl.1 a.22
  | .id.1 ↦ b c ⤇
      ((abstract_backward_cube_seed f
          (abstract_backward_cube_swap23 (abstract_backward_cube_swap12 q))
          .snd)⁽³¹²⁾) .id.1 b.22 c.22
  | .trr.2 ↦ a ⤇
      ((abstract_backward_cube_seed f (abstract_backward_cube_swap23 q)
          .snd)⁽¹³²⁾) .trr.2 a.22
  | .trl.2 ↦ a ⤇
      ((abstract_backward_cube_seed f (abstract_backward_cube_swap23 q)
          .snd)⁽¹³²⁾) .trl.2 a.22
  | .liftr.2 ↦ a ⤇
      ((abstract_backward_cube_seed f (abstract_backward_cube_swap23 q)
          .snd)⁽¹³²⁾) .liftr.2 a.22
  | .liftl.2 ↦ a ⤇
      ((abstract_backward_cube_seed f (abstract_backward_cube_swap23 q)
          .snd)⁽¹³²⁾) .liftl.2 a.22
  | .id.2 ↦ b c ⤇
      ((abstract_backward_cube_seed f (abstract_backward_cube_swap23 q)
          .snd)⁽¹³²⁾) .id.2 b.22 c.22
  | .trr.3 ↦ a ⤇ (abstract_backward_cube_seed f q .snd) .trr.3 a.22
  | .trl.3 ↦ a ⤇ (abstract_backward_cube_seed f q .snd) .trl.3 a.22
  | .liftr.3 ↦ a ⤇ (abstract_backward_cube_seed f q .snd) .liftr.3 a.22
  | .liftl.3 ↦ a ⤇ (abstract_backward_cube_seed f q .snd) .liftl.3 a.22
  | .id.3 ↦ b c ⤇ (abstract_backward_cube_seed f q .snd) .id.3 b.22 c.22
  | .trr.p ⤇ a ⤇
      (right.0 (abstract_backward_cube_fresh_base q.0 q.1 q.2) .wit a.222)
        .fst
  | .trl.p ⤇ a ⤇
      (left.0 (abstract_backward_cube_fresh_base q.0 q.1 q.2) .wit a.222)
        .fst
  | .liftr.p ⤇ a ⤇
      (right.0 (abstract_backward_cube_fresh_base q.0 q.1 q.2) .wit a.222)
        .snd
  | .liftl.p ⤇ a ⤇
      (left.0 (abstract_backward_cube_fresh_base q.0 q.1 q.2) .wit a.222)
        .snd
  | .id.p ⤇ b c ⤇
      let x ≔ abstract_backward_cube_fresh_base q.0 q.1 q.2 in
      let k
        ≔ abstract_backward_cube_direct_child_b x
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
               ((c.012, (c.112, c.212)), (c.022, (c.122, c.222)))))) in
      let a ≔ abstract_backward_grid_inverse cube_dimension_three x k in
      let U ≔ AbstractBackwardGridPick cube_dimension_three x a in
      let u ≔ abstract_backward_grid_required cube_dimension_three x k in
      let w ≔ abstract_backward_grid_selected cube_dimension_three x a in
      let r ≔ abstract_backward_grid_child cube_dimension_three x a u in
      let H : U → AbstractBackwardCubeFirst r
        ≔ g ↦
          abstract_backward_cube_recursive_first f.0
            (abstract_backward_grid_child cube_dimension_three x a g)
            right.0 left.0 in
      let p
        ≔ outer.ap U (AbstractBackwardCubeFirst r) H u w
            (abstract_backward_grid_path cube_dimension_three x k) in
      abstract_backward_cube_recursive_code_at f.0 r right.0 left.0 (H w) p]]

def abstract_backward_cube_recursive_code
  (f : FillAt cube_dimension_two AbstractBackwardFamily)
  (q : AbstractBackwardCubeBoundary) (right : AbstractBackwardCubeRight)
  (left : AbstractBackwardCubeLeft)
  : AbstractBackwardCubeCode q
      (abstract_backward_cube_recursive_first f q right left)
  ≔ abstract_backward_cube_recursive_code_at f q right left
      (abstract_backward_cube_recursive_first f q right left) rfl.

def abstract_backward_cube_right : AbstractBackwardCubeRight
  ≔ direct_fresh_fill cube_dimension_three AbstractBackwardFamily
      CompatibleSectionFamily abstract_backward_right
      (compatible_section_fill_n cube_dimension_three)

def abstract_backward_cube_left : AbstractBackwardCubeLeft
  ≔ direct_fresh_fill cube_dimension_three AbstractBackwardFamily
      CompatibleSectionFamily abstract_backward_left
      (compatible_section_fill_n cube_dimension_three)

def abstract_backward_cube_fill
  (f : FillAt cube_dimension_two AbstractBackwardFamily)
  : FillAt cube_dimension_three AbstractBackwardFamily
  ≔ q ↦ (
  abstract_backward_cube_recursive_first f q abstract_backward_cube_right
    abstract_backward_cube_left,
  abstract_backward_cube_recursive_code f q abstract_backward_cube_right
    abstract_backward_cube_left)
