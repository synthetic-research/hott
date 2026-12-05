import "outer_fragment"
import "backward_step"

def back_fibre_round (r : BackRelativeState) (z : BackRelative r) : eq (BackRelative r) (decode_back r (encode_back r z)) z ≔ rfl.
