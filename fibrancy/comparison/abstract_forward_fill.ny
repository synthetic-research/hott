import "../foundations/outer_fragment"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "comparison_tower"
import "abstract_forward_family"
import "abstract_bridge"
import "abstract_square"
import "abstract_cube"

def abstract_fill1 : FillAt (suc. zero.) AbstractForwardFamily
  ≔ abstract_bridge_fill abstract_forward_centre

def abstract_fill2 : FillAt d2 AbstractForwardFamily
  ≔ abstract_square_fill abstract_fill1

def abstract_fill3 : FillAt d3 AbstractForwardFamily
  ≔ abstract_cube_fill abstract_fill2

def forward_cube_fill : FillAt d3 ForwardFamily
  ≔ pull_fill_n d3 ForwardFamily AbstractForwardFamily abstract_forward_rep
      abstract_fill3
