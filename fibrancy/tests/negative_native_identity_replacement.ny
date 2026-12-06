import "../foundations/outer_fragment"
import "../comparison/native_identity_replacement"

{` Test conversion of the entire native replacement, not propositional eta. `}
def bad_native_identity_replacement (r : NativeReplacementBoundary)
  (w : NativeReplacementFibre r)
  : eq (NativeReplacementFibre r) (native_replace r w) w
  ≔ rfl.
