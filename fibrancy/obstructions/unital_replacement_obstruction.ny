import "../foundations/outer_fragment"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/unital_replacement"
import "root_eta"
import "bridge_selection_square"

{` The unit is a substantive strengthening. In the existing weak
family there is a complete depth-zero replacement and fillers at
depth zero and one, but no replacement operation can satisfy the
outer unit law. Otherwise the unital successor produces the
forbidden square. This is not a refutation for the comparison
families. `}
def no_bridge_selection_unital_replacement
  (h : UnitalEndpointReplacement PointedBridgeSelectionFamily)
  : Empty
  ≔ no_dimension_two_fill
      (successor_from_unital (suc. zero.) PointedBridgeSelectionFamily h
         bridge_selection_fill1)
