import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/direct_fresh_parameters"
import "../boundary/present_axis_seeds"
import "observation_families"
import "abstract_forward_family"
import "abstract_backward_family"
import "abstract_backward_grid"
import "abstract_forward_bridge"
import "abstract_backward_bridge"

{` One present direction supplies both local observation/comparison
pairs and a child function over the whole independent parameter
grid. The depth-n section is the only filling input. `}
def AbstractPresentData (n k : Dim) (G : Family)
  (right left : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (I : (CompleteFamily G) .base → Type)
  (child : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (q : (boundary_n (suc. n) G) .base)
  : Type
  ≔ sig (
  right_value : PresentObservation n k G CompatibleSectionFamily right q,
  left_value : PresentObservation n k G CompatibleSectionFamily left q,
  child_value : (p : DirectFreshParam n G I (present_cell n k G q))
                → PresentChild n k G G I child q p )

def abstract_present_seed (n k : Dim) (G : Family)
  (right left : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (I : (CompleteFamily G) .base → Type)
  (child : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (f : FillAt n G) (q : (boundary_n (suc. n) G) .base)
  : AbstractPresentData n k G right left I child q
  ≔ (
  right_value ≔
    present_observation_seed n k G CompatibleSectionFamily right f q,
  left_value ≔
    present_observation_seed n k G CompatibleSectionFamily left f q,
  child_value ≔ present_child_seed n k G G I child f q)

def abstract_forward_present (n k : Dim)
  (f : FillAt n AbstractForwardFamily)
  (q : (boundary_n (suc. n) AbstractForwardFamily) .base)
  : AbstractPresentData n k AbstractForwardFamily
      abstract_forward_cell_right abstract_forward_cell_left
      AbstractForwardFreshInput abstract_forward_child_map q
  ≔ abstract_present_seed n k AbstractForwardFamily
      abstract_forward_cell_right abstract_forward_cell_left
      AbstractForwardFreshInput abstract_forward_child_map f q

def abstract_backward_present (n k : Dim)
  (f : FillAt n AbstractBackwardFamily)
  (q : (boundary_n (suc. n) AbstractBackwardFamily) .base)
  : AbstractPresentData n k AbstractBackwardFamily abstract_backward_right
      abstract_backward_left AbstractBackwardChoice
      abstract_backward_child_map q
  ≔ abstract_present_seed n k AbstractBackwardFamily
      abstract_backward_right abstract_backward_left AbstractBackwardChoice
      abstract_backward_child_map f q

{` The native bridge right method agrees with the seed package at
dimension zero; this checks more than the inhabitance of its type. `}
def abstract_forward_present_bridge_right
  (f : FillAt zero. AbstractForwardFamily)
  (q : AbstractForwardBridgeBoundary)
  : eq
      (PresentObservation zero. zero. AbstractForwardFamily
         CompatibleSectionFamily abstract_forward_cell_right q)
      (abstract_forward_present zero. zero. f q .right_value)
      (present_observation_actual zero. zero. AbstractForwardFamily
         CompatibleSectionFamily abstract_forward_cell_right q
         (abstract_forward_bridge_fill f q))
  ≔ rfl.

def abstract_forward_present_bridge_child
  (f : FillAt zero. AbstractForwardFamily)
  (q : AbstractForwardBridgeBoundary)
  (p : DirectFreshParam zero. AbstractForwardFamily
         AbstractForwardFreshInput
         (present_cell zero. zero. AbstractForwardFamily q))
  : eq
      (PresentChild zero. zero. AbstractForwardFamily AbstractForwardFamily
         AbstractForwardFreshInput abstract_forward_child_map q p)
      (abstract_forward_present zero. zero. f q .child_value p)
      (present_child_actual zero. zero. AbstractForwardFamily
         AbstractForwardFamily AbstractForwardFreshInput
         abstract_forward_child_map q p (abstract_forward_bridge_fill f q))
  ≔ rfl.
