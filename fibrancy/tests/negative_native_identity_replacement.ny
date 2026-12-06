import "../foundations/outer_fragment"
import "../comparison/native_identity_replacement"

{` Test conversion of the entire native patch, not propositional eta. `}
def bad_native_identity_patch (r : NativePatchBoundary)
  (w : NativePatchFibre r)
  : eq (NativePatchFibre r) (native_patch r w) w
  ≔ rfl.
