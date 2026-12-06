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

def abstract_backward_bridge_previous : Dim ≔ zero.

def abstract_backward_bridge_dimension : Dim
  ≔ suc. abstract_backward_bridge_previous

def AbstractBackwardBridgeBoundary : Type
  ≔ (boundary_n abstract_backward_bridge_dimension AbstractBackwardFamily)
      .base

def AbstractBackwardBridgeFirst (r : AbstractBackwardBridgeBoundary) : Type
  ≔ Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst)

def AbstractBackwardBridgeCode (r : AbstractBackwardBridgeBoundary)
  (v : AbstractBackwardBridgeFirst r)
  : Type
  ≔ Br FibrancyComparisonWithBridgeEquiv (r .s2 .N) (r .s2 .A) (r .s2 .B)
      (r .s2 .e) v (r .s2 .Bf) (r .z0 .snd) (r .z1 .snd)

def abstract_backward_bridge_seed
  (f : FillAt abstract_backward_bridge_previous AbstractBackwardFamily)
  (q : AbstractBackwardBridgeBoundary)
  : Br
      ((boundary_n abstract_backward_bridge_previous AbstractBackwardFamily)
         .fibre) (q .s2) (f (q .s0)) (f (q .s1))
  ≔ rel f (q .s2)

def abstract_backward_bridge_cell (q0 q1 : AbstractBackwardBridgeBoundary)
  (q2 : Br AbstractBackwardBridgeBoundary q0 q1)
  : Cell AbstractBackwardBridgeBoundary
  ≔ (lo ≔ q0, hi ≔ q1, mid ≔ q2)

def AbstractBackwardBridgeRight : Type
  ≔ (x : Cell AbstractBackwardBridgeBoundary)
    → (boundary_n abstract_backward_bridge_dimension
         CompatibleSectionFamily) .fibre
        (direct_fresh_boundary abstract_backward_bridge_dimension
           AbstractBackwardFamily CompatibleSectionFamily
           abstract_backward_right x)

def AbstractBackwardBridgeLeft : Type
  ≔ (x : Cell AbstractBackwardBridgeBoundary)
    → (boundary_n abstract_backward_bridge_dimension
         CompatibleSectionFamily) .fibre
        (direct_fresh_boundary abstract_backward_bridge_dimension
           AbstractBackwardFamily CompatibleSectionFamily
           abstract_backward_left x)

def abstract_backward_bridge_child_a
  (x : Cell AbstractBackwardBridgeBoundary)
  (b : ParameterAt abstract_backward_bridge_dimension
         AbstractBackwardFamily (s ↦ s .A) (x .lo))
  (c : ParameterAt abstract_backward_bridge_dimension
         AbstractBackwardFamily (s ↦ s .A) (x .hi))
  : AbstractBackwardGridA abstract_backward_bridge_dimension x
  ≔ direct_pack_fresh_endpoints abstract_backward_bridge_dimension
      AbstractBackwardFamily (s ↦ s .A) x b c

def abstract_backward_bridge_child_b
  (x : Cell AbstractBackwardBridgeBoundary)
  (b : ParameterAt abstract_backward_bridge_dimension
         AbstractBackwardFamily (s ↦ s .B) (x .lo))
  (c : ParameterAt abstract_backward_bridge_dimension
         AbstractBackwardFamily (s ↦ s .B) (x .hi))
  : AbstractBackwardGridB abstract_backward_bridge_dimension x
  ≔ direct_pack_fresh_endpoints abstract_backward_bridge_dimension
      AbstractBackwardFamily (s ↦ s .B) x b c

def abstract_backward_bridge_child
  (x : Cell AbstractBackwardBridgeBoundary)
  (a : AbstractBackwardGridA abstract_backward_bridge_dimension x)
  : AbstractBackwardBridgeBoundary
  ≔ abstract_backward_grid_child abstract_backward_bridge_dimension x a
      (abstract_backward_grid_selected abstract_backward_bridge_dimension x
         a)

def abstract_backward_bridge_first
  (f : FillAt abstract_backward_bridge_previous AbstractBackwardFamily)
  (q : AbstractBackwardBridgeBoundary)
  (right : AbstractBackwardBridgeRight) (left : AbstractBackwardBridgeLeft)
  : AbstractBackwardBridgeFirst q
  ≔ [
| .trr.1 ↦ b ↦ (abstract_backward_bridge_seed f q .fst) .trr b
| .trl.1 ↦ b ↦ (abstract_backward_bridge_seed f q .fst) .trl b
| .liftr.1 ↦ b ↦ (abstract_backward_bridge_seed f q .fst) .liftr b
| .liftl.1 ↦ b ↦ (abstract_backward_bridge_seed f q .fst) .liftl b
| .id.1 ↦ b c ↦ (abstract_backward_bridge_seed f q .fst) .id b c
| .trr.p ⤇ b ⤇
    (right.0 (abstract_backward_bridge_cell q.0 q.1 q.2) .obs b.2) .fst
| .trl.p ⤇ b ⤇
    (left.0 (abstract_backward_bridge_cell q.0 q.1 q.2) .obs b.2) .fst
| .liftr.p ⤇ b ⤇
    (right.0 (abstract_backward_bridge_cell q.0 q.1 q.2) .obs b.2) .snd
| .liftl.p ⤇ b ⤇
    (left.0 (abstract_backward_bridge_cell q.0 q.1 q.2) .obs b.2) .snd
| .id.p ⤇ b c ⤇
    abstract_backward_bridge_first f.0
      (abstract_backward_bridge_child
         (abstract_backward_bridge_cell q.0 q.1 q.2)
         (abstract_backward_bridge_child_a
            (abstract_backward_bridge_cell q.0 q.1 q.2) (b.0, (b.1, b.2))
            (c.0, (c.1, c.2)))) right.0 left.0]

def abstract_backward_bridge_code_at
  (f : FillAt abstract_backward_bridge_previous AbstractBackwardFamily)
  (q : AbstractBackwardBridgeBoundary)
  (right : AbstractBackwardBridgeRight) (left : AbstractBackwardBridgeLeft)
  (v : AbstractBackwardBridgeFirst q)
  (h : eq (AbstractBackwardBridgeFirst q)
         (abstract_backward_bridge_first f q right left) v)
  : AbstractBackwardBridgeCode q v
  ≔ match h [
| rfl. ↦ [
  | .trr.1 ↦ a ↦ (abstract_backward_bridge_seed f q .snd) .trr a
  | .trl.1 ↦ a ↦ (abstract_backward_bridge_seed f q .snd) .trl a
  | .liftr.1 ↦ a ↦ (abstract_backward_bridge_seed f q .snd) .liftr a
  | .liftl.1 ↦ a ↦ (abstract_backward_bridge_seed f q .snd) .liftl a
  | .id.1 ↦ b c ↦ (abstract_backward_bridge_seed f q .snd) .id b c
  | .trr.p ⤇ a ⤇
      (right.0 (abstract_backward_bridge_cell q.0 q.1 q.2) .wit a.2) .fst
  | .trl.p ⤇ a ⤇
      (left.0 (abstract_backward_bridge_cell q.0 q.1 q.2) .wit a.2) .fst
  | .liftr.p ⤇ a ⤇
      (right.0 (abstract_backward_bridge_cell q.0 q.1 q.2) .wit a.2) .snd
  | .liftl.p ⤇ a ⤇
      (left.0 (abstract_backward_bridge_cell q.0 q.1 q.2) .wit a.2) .snd
  | .id.p ⤇ b c ⤇
      let x ≔ abstract_backward_bridge_cell q.0 q.1 q.2 in
      let k
        ≔ abstract_backward_bridge_child_b x (b.0, (b.1, b.2))
            (c.0, (c.1, c.2)) in
      let a
        ≔ abstract_backward_grid_inverse abstract_backward_bridge_dimension
            x k in
      let U
        ≔ AbstractBackwardGridPick abstract_backward_bridge_dimension x a
        in
      let u
        ≔ abstract_backward_grid_required
            abstract_backward_bridge_dimension x k in
      let w
        ≔ abstract_backward_grid_selected
            abstract_backward_bridge_dimension x a in
      let r
        ≔ abstract_backward_grid_child abstract_backward_bridge_dimension x
            a u in
      let H : U → AbstractBackwardBridgeFirst r
        ≔ g ↦
          abstract_backward_bridge_first f.0
            (abstract_backward_grid_child
               abstract_backward_bridge_dimension x a g) right.0 left.0 in
      let p
        ≔ outer.ap U (AbstractBackwardBridgeFirst r) H u w
            (abstract_backward_grid_path abstract_backward_bridge_dimension
               x k) in
      abstract_backward_bridge_code_at f.0 r right.0 left.0 (H w) p]]

def abstract_backward_bridge_code
  (f : FillAt abstract_backward_bridge_previous AbstractBackwardFamily)
  (q : AbstractBackwardBridgeBoundary)
  (right : AbstractBackwardBridgeRight) (left : AbstractBackwardBridgeLeft)
  : AbstractBackwardBridgeCode q
      (abstract_backward_bridge_first f q right left)
  ≔ abstract_backward_bridge_code_at f q right left
      (abstract_backward_bridge_first f q right left) rfl.

def abstract_backward_bridge_right : AbstractBackwardBridgeRight
  ≔ direct_fresh_fill abstract_backward_bridge_dimension
      AbstractBackwardFamily CompatibleSectionFamily
      abstract_backward_right
      (compatible_section_fill_n abstract_backward_bridge_dimension)

def abstract_backward_bridge_left : AbstractBackwardBridgeLeft
  ≔ direct_fresh_fill abstract_backward_bridge_dimension
      AbstractBackwardFamily CompatibleSectionFamily abstract_backward_left
      (compatible_section_fill_n abstract_backward_bridge_dimension)

def abstract_backward_bridge_fill
  (f : FillAt abstract_backward_bridge_previous AbstractBackwardFamily)
  : FillAt abstract_backward_bridge_dimension AbstractBackwardFamily
  ≔ q ↦ (
  abstract_backward_bridge_first f q abstract_backward_bridge_right
    abstract_backward_bridge_left,
  abstract_backward_bridge_code f q abstract_backward_bridge_right
    abstract_backward_bridge_left)
