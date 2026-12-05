import "outer_fragment"
import "contraction"
import "bridge_iso"
import "transfer"
import "uniform_local"
import "fibre_step"
import "retract_total"

{` The proved retraction is in the direction from RelativeFibre to Step. `}
def totalStepFromRelative (r : RelativeState) (t : Total (RelativeFibre r)) : Total (Step r) ≔
  totalRetract (RelativeFibre r) (Step r) (encodeStep r) (decodeStep r) (stepRound r) t

{` The missing round trip is an explicit hypothesis, not an axiom. `}
def FibreEta : Type ≔ (r : RelativeState) (z : RelativeFibre r) → eq (RelativeFibre r) (decodeStep r (encodeStep r z)) z

def totalRelativeFromStep (r : RelativeState) (eta : FibreEta) (t : Total (Step r)) : Total (RelativeFibre r) ≔
  totalRetract (Step r) (RelativeFibre r) (decodeStep r) (encodeStep r) (eta r) t

def totalRelativeFromChildren (r : RelativeState) (eta : FibreEta) (c : (b : ChildInput r) → Total (ChildFamily r b)) : Total (RelativeFibre r) ≔
  totalRelativeFromStep r eta (totalStep r c)

{` Conditional nested corecursion.  The compiler does not verify productivity.
   A stronger soundness/productivity argument is required before treating
   this as a metatheoretic proof. `}
def totalForwardAssumingEta (eta : FibreEta) (s : ForwardState) : Total (ForwardFibre s) ≔ [
| .centre ↦ (transfer (s .A) (s .B) (s .e) (s .Af), transferCompare (s .A) (s .B) (s .e) (s .Af))
| .id.p ↦ z0 z1 ↦
    let r : RelativeState ≔ (s0 ≔ s.0, s1 ≔ s.1, s2 ≔ s.2, z0 ≔ z0, z1 ≔ z1) in
    totalRelativeFromChildren r eta.0 (b ↦ totalForwardAssumingEta eta.0 (longChild r b))]
