import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "forward"
import "../boundary/hereditary_retract"

{` The proved retraction is in the direction from RelativeFibre to Step. `}
def total_step_from_relative (r : RelativeState)
  (t : Total (RelativeFibre r))
  : Total (Step r)
  ≔ total_retract (RelativeFibre r) (Step r) (encode_step r)
      (decode_step r) (step_round r) t

{` The missing round trip is an explicit hypothesis, not an axiom. `}
def FibreEta : Type
  ≔ (r : RelativeState) (z : RelativeFibre r)
    → eq (RelativeFibre r) (decode_step r (encode_step r z)) z

def total_relative_from_step (r : RelativeState) (eta : FibreEta)
  (t : Total (Step r))
  : Total (RelativeFibre r)
  ≔ total_retract (Step r) (RelativeFibre r) (decode_step r)
      (encode_step r) (eta r) t

def total_relative_from_children (r : RelativeState) (eta : FibreEta)
  (c : (b : ChildInput r) → Total (ChildFamily r b))
  : Total (RelativeFibre r)
  ≔ total_relative_from_step r eta (total_step r c)

{` Conditional nested corecursion.  The compiler does not verify productivity.
A stronger soundness/productivity argument is required before treating
this as a metatheoretic proof. `}
def total_forward_assuming_eta (eta : FibreEta) (s : ForwardState)
  : Total (ForwardFibre s)
  ≔ [
| .centre ↦ (
    transfer (s .A) (s .B) (s .e) (s .Af),
    transfer_compare (s .A) (s .B) (s .e) (s .Af))
| .id.p ↦ z0 z1 ↦
    let r : RelativeState ≔ (
      s0 ≔ s.0,
      s1 ≔ s.1,
      s2 ≔ s.2,
      z0 ≔ z0,
      z1 ≔ z1) in
    total_relative_from_children r eta.0
      (b ↦ total_forward_assuming_eta eta.0 (long_child r b))]
