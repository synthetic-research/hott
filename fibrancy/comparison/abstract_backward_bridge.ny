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

def abstract_back_bridge_previous : Dim ≔ zero.

def abstract_back_bridge_depth : Dim ≔ suc. abstract_back_bridge_previous

def AbstractBackBridgeBoundary : Type
  ≔ (boundary_n abstract_back_bridge_depth AbstractBackwardFamily) .base

def AbstractBackBridgeFirst (r : AbstractBackBridgeBoundary) : Type
  ≔ Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst)

def AbstractBackBridgeCode (r : AbstractBackBridgeBoundary)
  (v : AbstractBackBridgeFirst r)
  : Type
  ≔ Br FibIsoWithNext (r .s2 .N) (r .s2 .A) (r .s2 .B) (r .s2 .e) v
      (r .s2 .Bf) (r .z0 .snd) (r .z1 .snd)

def abstract_back_bridge_seed
  (f : FillAt abstract_back_bridge_previous AbstractBackwardFamily)
  (q : AbstractBackBridgeBoundary)
  : Br
      ((boundary_n abstract_back_bridge_previous AbstractBackwardFamily)
         .fibre) (q .s2) (f (q .s0)) (f (q .s1))
  ≔ rel f (q .s2)

def abstract_back_bridge_cell (q0 q1 : AbstractBackBridgeBoundary)
  (q2 : Br AbstractBackBridgeBoundary q0 q1)
  : Cell AbstractBackBridgeBoundary
  ≔ (lo ≔ q0, hi ≔ q1, mid ≔ q2)

def AbstractBackBridgeRight : Type
  ≔ (x : Cell AbstractBackBridgeBoundary)
    → (boundary_n abstract_back_bridge_depth CompatibleSectionFamily)
        .fibre
        (direct_fresh_boundary abstract_back_bridge_depth
           AbstractBackwardFamily CompatibleSectionFamily
           abstract_back_right x)

def AbstractBackBridgeLeft : Type
  ≔ (x : Cell AbstractBackBridgeBoundary)
    → (boundary_n abstract_back_bridge_depth CompatibleSectionFamily)
        .fibre
        (direct_fresh_boundary abstract_back_bridge_depth
           AbstractBackwardFamily CompatibleSectionFamily
           abstract_back_left x)

def abstract_back_bridge_child_a (x : Cell AbstractBackBridgeBoundary)
  (b : ParameterAt abstract_back_bridge_depth AbstractBackwardFamily
         (s ↦ s .A) (x .lo))
  (c : ParameterAt abstract_back_bridge_depth AbstractBackwardFamily
         (s ↦ s .A) (x .hi))
  : AbstractBackGridA abstract_back_bridge_depth x
  ≔ direct_pack_fresh_endpoints abstract_back_bridge_depth
      AbstractBackwardFamily (s ↦ s .A) x b c

def abstract_back_bridge_child_b (x : Cell AbstractBackBridgeBoundary)
  (b : ParameterAt abstract_back_bridge_depth AbstractBackwardFamily
         (s ↦ s .B) (x .lo))
  (c : ParameterAt abstract_back_bridge_depth AbstractBackwardFamily
         (s ↦ s .B) (x .hi))
  : AbstractBackGridB abstract_back_bridge_depth x
  ≔ direct_pack_fresh_endpoints abstract_back_bridge_depth
      AbstractBackwardFamily (s ↦ s .B) x b c

def abstract_back_bridge_child (x : Cell AbstractBackBridgeBoundary)
  (a : AbstractBackGridA abstract_back_bridge_depth x)
  : AbstractBackBridgeBoundary
  ≔ abstract_back_grid_child abstract_back_bridge_depth x a
      (abstract_back_grid_selected abstract_back_bridge_depth x a)

def abstract_back_bridge_first
  (f : FillAt abstract_back_bridge_previous AbstractBackwardFamily)
  (q : AbstractBackBridgeBoundary) (right : AbstractBackBridgeRight)
  (left : AbstractBackBridgeLeft)
  : AbstractBackBridgeFirst q
  ≔ [
| .trr.1 ↦ b ↦ (abstract_back_bridge_seed f q .fst) .trr b
| .trl.1 ↦ b ↦ (abstract_back_bridge_seed f q .fst) .trl b
| .liftr.1 ↦ b ↦ (abstract_back_bridge_seed f q .fst) .liftr b
| .liftl.1 ↦ b ↦ (abstract_back_bridge_seed f q .fst) .liftl b
| .id.1 ↦ b c ↦ (abstract_back_bridge_seed f q .fst) .id b c
| .trr.p ⤇ b ⤇
    (right.0 (abstract_back_bridge_cell q.0 q.1 q.2) .obs b.2) .fst
| .trl.p ⤇ b ⤇
    (left.0 (abstract_back_bridge_cell q.0 q.1 q.2) .obs b.2) .fst
| .liftr.p ⤇ b ⤇
    (right.0 (abstract_back_bridge_cell q.0 q.1 q.2) .obs b.2) .snd
| .liftl.p ⤇ b ⤇
    (left.0 (abstract_back_bridge_cell q.0 q.1 q.2) .obs b.2) .snd
| .id.p ⤇ b c ⤇
    abstract_back_bridge_first f.0
      (abstract_back_bridge_child (abstract_back_bridge_cell q.0 q.1 q.2)
         (abstract_back_bridge_child_a
            (abstract_back_bridge_cell q.0 q.1 q.2) (b.0, (b.1, b.2))
            (c.0, (c.1, c.2)))) right.0 left.0]

def abstract_back_bridge_code_at
  (f : FillAt abstract_back_bridge_previous AbstractBackwardFamily)
  (q : AbstractBackBridgeBoundary) (right : AbstractBackBridgeRight)
  (left : AbstractBackBridgeLeft) (v : AbstractBackBridgeFirst q)
  (h : eq (AbstractBackBridgeFirst q)
         (abstract_back_bridge_first f q right left) v)
  : AbstractBackBridgeCode q v
  ≔ match h [
| rfl. ↦ [
  | .trr.1 ↦ a ↦ (abstract_back_bridge_seed f q .snd) .trr a
  | .trl.1 ↦ a ↦ (abstract_back_bridge_seed f q .snd) .trl a
  | .liftr.1 ↦ a ↦ (abstract_back_bridge_seed f q .snd) .liftr a
  | .liftl.1 ↦ a ↦ (abstract_back_bridge_seed f q .snd) .liftl a
  | .id.1 ↦ b c ↦ (abstract_back_bridge_seed f q .snd) .id b c
  | .trr.p ⤇ a ⤇
      (right.0 (abstract_back_bridge_cell q.0 q.1 q.2) .wit a.2) .fst
  | .trl.p ⤇ a ⤇
      (left.0 (abstract_back_bridge_cell q.0 q.1 q.2) .wit a.2) .fst
  | .liftr.p ⤇ a ⤇
      (right.0 (abstract_back_bridge_cell q.0 q.1 q.2) .wit a.2) .snd
  | .liftl.p ⤇ a ⤇
      (left.0 (abstract_back_bridge_cell q.0 q.1 q.2) .wit a.2) .snd
  | .id.p ⤇ b c ⤇
      let x ≔ abstract_back_bridge_cell q.0 q.1 q.2 in
      let k
        ≔ abstract_back_bridge_child_b x (b.0, (b.1, b.2))
            (c.0, (c.1, c.2)) in
      let a ≔ abstract_back_grid_inverse abstract_back_bridge_depth x k in
      let U ≔ AbstractBackGridPick abstract_back_bridge_depth x a in
      let u ≔ abstract_back_grid_required abstract_back_bridge_depth x k in
      let w ≔ abstract_back_grid_selected abstract_back_bridge_depth x a in
      let r ≔ abstract_back_grid_child abstract_back_bridge_depth x a u in
      let H : U → AbstractBackBridgeFirst r
        ≔ g ↦
          abstract_back_bridge_first f.0
            (abstract_back_grid_child abstract_back_bridge_depth x a g)
            right.0 left.0 in
      let p
        ≔ outer.ap U (AbstractBackBridgeFirst r) H u w
            (abstract_back_grid_path abstract_back_bridge_depth x k) in
      abstract_back_bridge_code_at f.0 r right.0 left.0 (H w) p]]

def abstract_back_bridge_code
  (f : FillAt abstract_back_bridge_previous AbstractBackwardFamily)
  (q : AbstractBackBridgeBoundary) (right : AbstractBackBridgeRight)
  (left : AbstractBackBridgeLeft)
  : AbstractBackBridgeCode q (abstract_back_bridge_first f q right left)
  ≔ abstract_back_bridge_code_at f q right left
      (abstract_back_bridge_first f q right left) rfl.

def abstract_back_bridge_right : AbstractBackBridgeRight
  ≔ direct_fresh_fill abstract_back_bridge_depth AbstractBackwardFamily
      CompatibleSectionFamily abstract_back_right
      (compatible_section_fill_n abstract_back_bridge_depth)

def abstract_back_bridge_left : AbstractBackBridgeLeft
  ≔ direct_fresh_fill abstract_back_bridge_depth AbstractBackwardFamily
      CompatibleSectionFamily abstract_back_left
      (compatible_section_fill_n abstract_back_bridge_depth)

def abstract_back_bridge_fill
  (f : FillAt abstract_back_bridge_previous AbstractBackwardFamily)
  : FillAt abstract_back_bridge_depth AbstractBackwardFamily
  ≔ q ↦ (
  abstract_back_bridge_first f q abstract_back_bridge_right
    abstract_back_bridge_left,
  abstract_back_bridge_code f q abstract_back_bridge_right
    abstract_back_bridge_left)
