import "../foundations/outer_fragment"
import "../comparison/fibre_step"

def bad_forward_eta (r : RelativeState) (z : RelativeFibre r) : eq (RelativeFibre r) (decode_step r (encode_step r z)) z ≔ rfl.
