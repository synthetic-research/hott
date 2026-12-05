import "outer_fragment"
import "contraction"
import "bridgeiso"
import "transfer"
import "uniformlocal"
import "fiberstep"
import "retracttotal"

{` The proved retraction is in the direction from RelativeFiber to Step. `}
def totalStepFromRelative (r : RelativeState) (t : Total (RelativeFiber r)) : Total (Step r) ≔
  totalRetract (RelativeFiber r) (Step r) (encodeStep r) (decodeStep r) (stepRound r) t

{` The missing round trip is an explicit hypothesis, not an axiom. `}
def FiberEta : Type ≔ (r : RelativeState) (z : RelativeFiber r) → eq (RelativeFiber r) (decodeStep r (encodeStep r z)) z

def totalRelativeFromStep (r : RelativeState) (eta : FiberEta) (t : Total (Step r)) : Total (RelativeFiber r) ≔
  totalRetract (Step r) (RelativeFiber r) (decodeStep r) (encodeStep r) (eta r) t

def totalRelativeFromChildren (r : RelativeState) (eta : FiberEta) (c : (b : ChildInput r) → Total (ChildFamily r b)) : Total (RelativeFiber r) ≔
  totalRelativeFromStep r eta (totalStep r c)

{` Conditional nested corecursion.  The compiler does not verify productivity.
   A stronger soundness/productivity argument is required before treating
   this as a metatheoretic proof. `}
def totalForwardAssumingEta (eta : FiberEta) (s : ForwardState) : Total (ForwardFiber s) ≔ [
| .center ↦ (transfer (s .A) (s .B) (s .e) (s .Af), transferCompare (s .A) (s .B) (s .e) (s .Af))
| .id.p ↦ z0 z1 ↦
    let r : RelativeState ≔ (s0 ≔ s.0, s1 ≔ s.1, s2 ≔ s.2, z0 ≔ z0, z1 ≔ z1) in
    totalRelativeFromChildren r eta.0 (b ↦ totalForwardAssumingEta eta.0 (longChild r b))]
