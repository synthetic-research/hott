import "../foundations/outer_fragment"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "comparison_tower"
import "abstract_forward_family"
import "abstract_forward_bridge"
import "abstract_forward_square"
import "abstract_forward_cube"
import "cube_dimensions"

def abstract_forward_fill1 : FillAt (suc. zero.) AbstractForwardFamily
  ≔ abstract_forward_bridge_fill abstract_forward_centre

def abstract_forward_fill2
  : FillAt cube_dimension_two AbstractForwardFamily
  ≔ abstract_forward_square_fill abstract_forward_fill1

def abstract_forward_fill3
  : FillAt cube_dimension_three AbstractForwardFamily
  ≔ abstract_forward_cube_fill abstract_forward_fill2

def forward_cube_fill : FillAt cube_dimension_three ForwardFamily
  ≔ pull_fill_n cube_dimension_three ForwardFamily AbstractForwardFamily
      abstract_forward_rep abstract_forward_fill3
