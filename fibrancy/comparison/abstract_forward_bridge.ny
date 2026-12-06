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
import "abstract_forward_family"

def abstract_forward_bridge_previous : Dim ≔ zero.

def abstract_forward_bridge_dimension : Dim
  ≔ suc. abstract_forward_bridge_previous

def AbstractForwardBridgeBoundary : Type
  ≔ (boundary_n abstract_forward_bridge_dimension AbstractForwardFamily)
      .base

def AbstractForwardBridgeFirst (r : AbstractForwardBridgeBoundary) : Type
  ≔ Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst)

def AbstractForwardBridgeCode (r : AbstractForwardBridgeBoundary)
  (v : AbstractForwardBridgeFirst r)
  : Type
  ≔ Br FibrancyComparisonWithBridgeEquiv (r .s2 .N) (r .s2 .A) (r .s2 .B)
      (r .s2 .e) (r .s2 .Af) v (r .z0 .snd) (r .z1 .snd)

def abstract_forward_bridge_seed
  (f : FillAt abstract_forward_bridge_previous AbstractForwardFamily)
  (q : AbstractForwardBridgeBoundary)
  : Br
      ((boundary_n abstract_forward_bridge_previous AbstractForwardFamily)
         .fibre) (q .s2) (f (q .s0)) (f (q .s1))
  ≔ rel f (q .s2)

def abstract_forward_bridge_cell (q0 q1 : AbstractForwardBridgeBoundary)
  (q2 : Br AbstractForwardBridgeBoundary q0 q1)
  : Cell AbstractForwardBridgeBoundary
  ≔ (lo ≔ q0, hi ≔ q1, mid ≔ q2)

def AbstractForwardBridgeRight : Type
  ≔ (x : Cell AbstractForwardBridgeBoundary)
    → (boundary_n abstract_forward_bridge_dimension CompatibleSectionFamily)
        .fibre
        (direct_fresh_boundary abstract_forward_bridge_dimension
           AbstractForwardFamily CompatibleSectionFamily
           abstract_forward_cell_right x)

def AbstractForwardBridgeLeft : Type
  ≔ (x : Cell AbstractForwardBridgeBoundary)
    → (boundary_n abstract_forward_bridge_dimension CompatibleSectionFamily)
        .fibre
        (direct_fresh_boundary abstract_forward_bridge_dimension
           AbstractForwardFamily CompatibleSectionFamily
           abstract_forward_cell_left x)

def abstract_forward_bridge_child (x : Cell AbstractForwardBridgeBoundary)
  (b : ParameterAt abstract_forward_bridge_dimension AbstractForwardFamily
         (s ↦ s .B) (x .lo))
  (c : ParameterAt abstract_forward_bridge_dimension AbstractForwardFamily
         (s ↦ s .B) (x .hi))
  : AbstractForwardBridgeBoundary
  ≔ direct_fresh_param_boundary abstract_forward_bridge_dimension
      AbstractForwardFamily AbstractForwardFamily AbstractForwardFreshInput
      abstract_forward_child_map x
      (direct_pack_fresh_endpoints abstract_forward_bridge_dimension
         AbstractForwardFamily (s ↦ s .B) x b c)

def abstract_forward_bridge_first
  (f : FillAt abstract_forward_bridge_previous AbstractForwardFamily)
  (q : AbstractForwardBridgeBoundary) (right : AbstractForwardBridgeRight)
  (left : AbstractForwardBridgeLeft)
  : AbstractForwardBridgeFirst q
  ≔ [
| .trr.1 ↦ b ↦ (abstract_forward_bridge_seed f q .fst) .trr b
| .trl.1 ↦ b ↦ (abstract_forward_bridge_seed f q .fst) .trl b
| .liftr.1 ↦ b ↦ (abstract_forward_bridge_seed f q .fst) .liftr b
| .liftl.1 ↦ b ↦ (abstract_forward_bridge_seed f q .fst) .liftl b
| .id.1 ↦ b c ↦ (abstract_forward_bridge_seed f q .fst) .id b c
| .trr.p ⤇ b ⤇
    (right.0 (abstract_forward_bridge_cell q.0 q.1 q.2) .obs b.2) .fst
| .trl.p ⤇ b ⤇
    (left.0 (abstract_forward_bridge_cell q.0 q.1 q.2) .obs b.2) .fst
| .liftr.p ⤇ b ⤇
    (right.0 (abstract_forward_bridge_cell q.0 q.1 q.2) .obs b.2) .snd
| .liftl.p ⤇ b ⤇
    (left.0 (abstract_forward_bridge_cell q.0 q.1 q.2) .obs b.2) .snd
| .id.p ⤇ b c ⤇
    abstract_forward_bridge_first f.0
      (abstract_forward_bridge_child
         (abstract_forward_bridge_cell q.0 q.1 q.2) (b.0, (b.1, b.2))
         (c.0, (c.1, c.2))) right.0 left.0]

def abstract_forward_bridge_code
  (f : FillAt abstract_forward_bridge_previous AbstractForwardFamily)
  (q : AbstractForwardBridgeBoundary) (right : AbstractForwardBridgeRight)
  (left : AbstractForwardBridgeLeft)
  : AbstractForwardBridgeCode q
      (abstract_forward_bridge_first f q right left)
  ≔ [
| .trr.1 ↦ a ↦ (abstract_forward_bridge_seed f q .snd) .trr a
| .trl.1 ↦ a ↦ (abstract_forward_bridge_seed f q .snd) .trl a
| .liftr.1 ↦ a ↦ (abstract_forward_bridge_seed f q .snd) .liftr a
| .liftl.1 ↦ a ↦ (abstract_forward_bridge_seed f q .snd) .liftl a
| .id.1 ↦ b c ↦ (abstract_forward_bridge_seed f q .snd) .id b c
| .trr.p ⤇ a ⤇
    (right.0 (abstract_forward_bridge_cell q.0 q.1 q.2) .wit a.2) .fst
| .trl.p ⤇ a ⤇
    (left.0 (abstract_forward_bridge_cell q.0 q.1 q.2) .wit a.2) .fst
| .liftr.p ⤇ a ⤇
    (right.0 (abstract_forward_bridge_cell q.0 q.1 q.2) .wit a.2) .snd
| .liftl.p ⤇ a ⤇
    (left.0 (abstract_forward_bridge_cell q.0 q.1 q.2) .wit a.2) .snd
| .id.p ⤇ b c ⤇
    abstract_forward_bridge_code f.0
      (abstract_forward_bridge_child
         (abstract_forward_bridge_cell q.0 q.1 q.2) (b.0, (b.1, b.2))
         (c.0, (c.1, c.2))) right.0 left.0]

def abstract_forward_bridge_right : AbstractForwardBridgeRight
  ≔ direct_fresh_fill abstract_forward_bridge_dimension
      AbstractForwardFamily CompatibleSectionFamily
      abstract_forward_cell_right
      (compatible_section_fill_n abstract_forward_bridge_dimension)

def abstract_forward_bridge_left : AbstractForwardBridgeLeft
  ≔ direct_fresh_fill abstract_forward_bridge_dimension
      AbstractForwardFamily CompatibleSectionFamily
      abstract_forward_cell_left
      (compatible_section_fill_n abstract_forward_bridge_dimension)

def abstract_forward_bridge_fill
  (f : FillAt abstract_forward_bridge_previous AbstractForwardFamily)
  : FillAt abstract_forward_bridge_dimension AbstractForwardFamily
  ≔ q ↦ (
  abstract_forward_bridge_first f q abstract_forward_bridge_right
    abstract_forward_bridge_left,
  abstract_forward_bridge_code f q abstract_forward_bridge_right
    abstract_forward_bridge_left)
