import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/backward_specs"
import "../boundary/hereditary_inhabitance"
import "../boundary/compatible_sections"
import "../boundary/closed_lift_presentation"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../comparison/comparison_tower"
import "../comparison/inner_criterion"
import "../comparison/forward"
import "../comparison/backward"
import "../comparison/tower_lifts"
import "../comparison/diagonal_lifts"

{` An unconditional instance, using the local packages whose full
relative fibre representation was already proved. `}
def compatible_section_lift_presentation
  : ClosedLiftPresentation SectionSpec CompatibleSection
  ≔ [
| .right.p ↦ s0 s1 s2 a ↦
    let b ≔ selected_compatible_section s1 in
    (b, hereditary_compatible_section_bridge_by_rel s0 s1 s2 a b .centre)
| .left.p ↦ s0 s1 s2 b ↦
    let a ≔ selected_compatible_section s0 in
    (a, hereditary_compatible_section_bridge_by_rel s0 s1 s2 a b .centre)
| .next.p ↦ s0 s1 s2 a b ↦ (
    bridge_spec s0 s1 s2 a b,
    compatible_section_bridge_eqv s0 s1 s2 a b)]

def compatible_section_presented_fibrant (s : SectionSpec)
  : isFibrant (CompatibleSection s)
  ≔ fibrant_presented SectionSpec CompatibleSection
      compatible_section_lift_presentation s

{` Actual depth-zero lift operations, including arbitrary comparison
witnesses on the prescribed side, use the checked bridge fillers. `}
def forward_lifts0 : LiftOps (ForwardFamily .base) (ForwardFamily .fibre)
  ≔ lifts_from_two_depths ForwardFamily zero. forward_centre
      (r ↦
       fill_forward_boundary
         (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1))

def backward_lifts0
  : LiftOps (BackwardFamily .base) (BackwardFamily .fibre)
  ≔ lifts_from_two_depths BackwardFamily zero. backward_centre
      (r ↦
       fill_backward_boundary
         (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1))

{` At arbitrary tower states, the fixed-signature interpreter computes
the supplied right/left operation. These check the actual types, not
an analogous record of projected observations. `}
def forward_tower_right_law (d : ForwardTowerLifts)
  (s0 s1 : TowerBase ForwardFamily)
  (s2 : Br (TowerBase ForwardFamily) s0 s1)
  (a : TowerFibre ForwardFamily s0)
  : eq
      (Pair (TowerFibre ForwardFamily s1)
         (b ↦ rel (TowerFibre ForwardFamily) s2 a b))
      (let f ≔ rel (forward_presented_fibrant d) s2 in
       (f .trr a, f .liftr a)) (d .right s0 s1 s2 a)
  ≔ rfl.

def backward_tower_left_law (d : BackwardTowerLifts)
  (s0 s1 : TowerBase BackwardFamily)
  (s2 : Br (TowerBase BackwardFamily) s0 s1)
  (b : TowerFibre BackwardFamily s1)
  : eq
      (Pair (TowerFibre BackwardFamily s0)
         (a ↦ rel (TowerFibre BackwardFamily) s2 a b))
      (let f ≔ rel (backward_presented_fibrant d) s2 in
       (f .trl b, f .liftl b)) (d .left s0 s1 s2 b)
  ≔ rfl.
