import "../foundations/outer_fragment"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "comparison_tower"
import "abstract_backward_family"
import "abstract_backward_bridge"
import "abstract_backward_square"
import "abstract_backward_cube"

{` The actual backward sections provide all lower-depth inputs. `}
def abstract_backward_fill1 : FillAt (suc. zero.) AbstractBackwardFamily
  ≔ abstract_backward_bridge_fill abstract_backward_centre

def abstract_backward_fill2 : FillAt backward_d2 AbstractBackwardFamily
  ≔ abstract_backward_square_fill abstract_backward_fill1

def abstract_backward_fill3 : FillAt backward_d3 AbstractBackwardFamily
  ≔ backward_abstract_cube_fill abstract_backward_fill2

def backward_cube_fill : FillAt backward_d3 BackwardFamily
  ≔ pull_fill_n backward_d3 BackwardFamily AbstractBackwardFamily
      abstract_backward_rep abstract_backward_fill3
