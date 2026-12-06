import "../foundations/outer_fragment"
import "../foundations/fibrancy_transfer"

{` Full fixed-signature forwarding is well typed. The equality below
   is not a judgmental codata eta law in the pinned compiler. `}
def fib_copy (A : Type) (x : isFibrant A) : isFibrant A ≔ [
| .trr.p ↦ x.2 .trr
| .trl.p ↦ x.2 .trl
| .liftr.p ↦ x.2 .liftr
| .liftl.p ↦ x.2 .liftl
| .id.p ↦ x.2 .id]

def fib_copy_eta (A : Type) (x : isFibrant A) : eq (isFibrant A) (fib_copy A x) x ≔ rfl.
