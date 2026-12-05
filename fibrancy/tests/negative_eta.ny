import "outer_fragment"
import "fiberstep"
def badForwardEta (r : RelativeState) (z : RelativeFiber r) : eq (RelativeFiber r) (decodeStep r (encodeStep r z)) z ≔ rfl.
