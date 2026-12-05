import "outer_fragment"
import "backwardstep"
def backFiberRound (r : BackRelativeState) (z : BackRelative r) : eq (BackRelative r) (decodeBack r (encodeBack r z)) z ≔ rfl.
