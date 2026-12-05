import "outer_fragment"
import "fibre_step"
def badForwardEta (r : RelativeState) (z : RelativeFibre r) : eq (RelativeFibre r) (decodeStep r (encodeStep r z)) z ≔ rfl.
