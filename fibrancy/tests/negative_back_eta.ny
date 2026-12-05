import "outer_fragment"
import "backward_step"
def backFibreRound (r : BackRelativeState) (z : BackRelative r) : eq (BackRelative r) (decodeBack r (encodeBack r z)) z ≔ rfl.
