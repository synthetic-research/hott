import "generic_local"
import "outer_fragment"
import "bridge_iso"
import "transfer"
import "contraction"
import "fibre_step"
import "uniform_local"
import "total_assembly"

def longRightFill (r0 r1 : RelativeState) (r2 : Br RelativeState r0 r1)
  (z0 : RelativeFibre r0) (z1 : RelativeFibre r1)
  : Br Actual (rel longRight r2) (encodeStep r0 z0 .lr) (encodeStep r1 z1 .lr) ≔
    totalActualBridgeByRel (longRight r0) (longRight r1) (rel longRight r2)
      (encodeStep r0 z0 .lr) (encodeStep r1 z1 .lr) .centre

def longLeftFill (r0 r1 : RelativeState) (r2 : Br RelativeState r0 r1)
  (z0 : RelativeFibre r0) (z1 : RelativeFibre r1)
  : Br Actual (rel longLeft r2) (encodeStep r0 z0 .ll) (encodeStep r1 z1 .ll) ≔
    totalActualBridgeByRel (longLeft r0) (longLeft r1) (rel longLeft r2)
      (encodeStep r0 z0 .ll) (encodeStep r1 z1 .ll) .centre

def longChildFill (r0 r1 : RelativeState) (r2 : Br RelativeState r0 r1)
  (z0 : RelativeFibre r0) (z1 : RelativeFibre r1)
  (b0 : ChildInput r0) (b1 : ChildInput r1) (b2 : Br ChildInput r2 b0 b1)
  : Br ForwardFibre (rel longChild r2 b2) (encodeStep r0 z0 .li b0) (encodeStep r1 z1 .li b1) ≔
    canonical (s0 ≔ longChild r0 b0, s1 ≔ longChild r1 b1, s2 ≔ rel longChild r2 b2,
      z0 ≔ encodeStep r0 z0 .li b0, z1 ≔ encodeStep r1 z1 .li b1)

def stepBridgeFill (r0 r1 : RelativeState) (r2 : Br RelativeState r0 r1)
  (z0 : RelativeFibre r0) (z1 : RelativeFibre r1)
  : Br Step r2 (encodeStep r0 z0) (encodeStep r1 z1) ≔ (
    lr ≔ longRightFill r0 r1 r2 z0 z1,
    ll ≔ longLeftFill r0 r1 r2 z0 z1,
    li ≔ b ⤇ longChildFill r0 r1 r2 z0 z1 b.0 b.1 b.2)

def SquareState : Type ≔ sig (
  r0 : RelativeState, r1 : RelativeState, r2 : Br RelativeState r0 r1,
  z0 : RelativeFibre r0, z1 : RelativeFibre r1)

def squareType (q : SquareState) : Type ≔ Br RelativeFibre (q .r2) (q .z0) (q .z1)

def swapSquare (q : SquareState) : SquareState ≔ (
  r0 ≔ (s0 ≔ q .r0 .s0, s1 ≔ q .r1 .s0, s2 ≔ q .r2 .s0, z0 ≔ q .r0 .z0, z1 ≔ q .r1 .z0),
  r1 ≔ (s0 ≔ q .r0 .s1, s1 ≔ q .r1 .s1, s2 ≔ q .r2 .s1, z0 ≔ q .r0 .z1, z1 ≔ q .r1 .z1),
  r2 ≔ (s0 ≔ q .r0 .s2, s1 ≔ q .r1 .s2, s2 ≔ sym (q .r2 .s2), z0 ≔ q .z0, z1 ≔ q .z1),
  z0 ≔ q .r2 .z0, z1 ≔ q .r2 .z1)

def squareSwap (q : SquareState) (w : squareType q) : squareType (swapSquare q) ≔ sym w

def swapTwice (q : SquareState) : eq SquareState (swapSquare (swapSquare q)) q ≔ rfl.

def firstStep (q : SquareState) : Br Step (q .r2) (encodeStep (q .r0) (q .z0)) (encodeStep (q .r1) (q .z1)) ≔
  stepBridgeFill (q .r0) (q .r1) (q .r2) (q .z0) (q .z1)

def secondStep (q : SquareState) : Br Step ((swapSquare q) .r2)
  (encodeStep ((swapSquare q) .r0) ((swapSquare q) .z0)) (encodeStep ((swapSquare q) .r1) ((swapSquare q) .z1)) ≔ firstStep (swapSquare q)

{` A cube of SquareStates supplies the four side faces, not the two
   distinguished square fillers. Reorient its faces into the third axis. `}
def faceY0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState ≔ (
  r0 ≔ q0 .r0, r1 ≔ q1 .r0, r2 ≔ q2 .r0, z0 ≔ q0 .z0, z1 ≔ q1 .z0)
def faceY1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState ≔ (
  r0 ≔ q0 .r1, r1 ≔ q1 .r1, r2 ≔ q2 .r1, z0 ≔ q0 .z1, z1 ≔ q1 .z1)
def faceX0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState ≔
  faceY0 (swapSquare q0) (swapSquare q1) (rel swapSquare q2)
def faceX1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState ≔
  faceY1 (swapSquare q0) (swapSquare q1) (rel swapSquare q2)

def sideY0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : squareType (faceY0 q0 q1 q2) ≔ q2 .z0
def sideY1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : squareType (faceY1 q0 q1 q2) ≔ q2 .z1
def sideX0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : squareType (faceX0 q0 q1 q2) ≔ q2 .r2 .z0
def sideX1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : squareType (faceX1 q0 q1 q2) ≔ q2 .r2 .z1

def crossY0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState ≔ swapSquare (faceY0 q0 q1 q2)
def crossY1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState ≔ swapSquare (faceY1 q0 q1 q2)
def crossX0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState ≔ swapSquare (faceX0 q0 q1 q2)
def crossX1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState ≔ swapSquare (faceX1 q0 q1 q2)

def crossSideY0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : squareType (crossY0 q0 q1 q2) ≔ sym (sideY0 q0 q1 q2)
def crossSideY1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : squareType (crossY1 q0 q1 q2) ≔ sym (sideY1 q0 q1 q2)
def crossSideX0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : squareType (crossX0 q0 q1 q2) ≔ sym (sideX0 q0 q1 q2)
def crossSideX1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : squareType (crossX1 q0 q1 q2) ≔ sym (sideX1 q0 q1 q2)

{` Specs do not depend on the fibre endpoints, so we can compute the
   third-direction specification without the missing square fillers. `}
def SpecState : Type ≔ sig (s0 : ForwardState, s1 : ForwardState, s2 : Br ForwardState s0 s1)
def forgetBoundary (r : RelativeState) : SpecState ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2)
def rightAt (p : SpecState) : LocalSpec ≔ specRight (p .s0) (p .s1) (p .s2)
def leftAt (p : SpecState) : LocalSpec ≔ specLeft (p .s0) (p .s1) (p .s2)

def crossParams (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : Br (Br SpecState)
      (rel forgetBoundary ((crossY0 q0 q1 q2) .r2)) (rel forgetBoundary ((crossY1 q0 q1 q2) .r2))
      (rel forgetBoundary ((crossX0 q0 q1 q2) .r2)) (rel forgetBoundary ((crossX1 q0 q1 q2) .r2)) ≔ (
  s0 ≔ sym (q0 .r2 .s2),
  s1 ≔ sym (q1 .r2 .s2),
  s2 ≔ (q2 .r2 .s2)⁽³²¹⁾)

def rightEdge (q : SquareState) (w : squareType q) : Br Actual (rel rightAt (rel forgetBoundary (q .r2)))
  (encodeStep (q .r0) (q .z0) .lr) (encodeStep (q .r1) (q .z1) .lr) ≔ (rel encodeStep (q .r2) w) .lr

def leftEdge (q : SquareState) (w : squareType q) : Br Actual (rel leftAt (rel forgetBoundary (q .r2)))
  (encodeStep (q .r0) (q .z0) .ll) (encodeStep (q .r1) (q .z1) .ll) ≔ (rel encodeStep (q .r2) w) .ll

def crossRightFill (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : Actual⁽ᵖᵖ⁾
    (rightAt⁽ᵖᵖ⁾ (crossParams q0 q1 q2))
    (rightEdge (crossY0 q0 q1 q2) (crossSideY0 q0 q1 q2))
    (rightEdge (crossY1 q0 q1 q2) (crossSideY1 q0 q1 q2))
    (rightEdge (crossX0 q0 q1 q2) (crossSideX0 q0 q1 q2))
    (rightEdge (crossX1 q0 q1 q2) (crossSideX1 q0 q1 q2)) ≔
  let u ≔ crossY0 q0 q1 q2 in let v ≔ crossY1 q0 q1 q2 in
  let w ≔ crossX0 q0 q1 q2 in let t ≔ crossX1 q0 q1 q2 in
  squareActual (longRight (u .r0)) (longRight (u .r1)) (longRight (v .r0)) (longRight (v .r1))
    (rel longRight (u .r2)) (rel longRight (v .r2)) (rel longRight (w .r2)) (rel longRight (t .r2))
    (rightAt⁽ᵖᵖ⁾ (crossParams q0 q1 q2))
    (encodeStep (u .r0) (u .z0) .lr) (encodeStep (u .r1) (u .z1) .lr)
    (encodeStep (v .r0) (v .z0) .lr) (encodeStep (v .r1) (v .z1) .lr)
    (rightEdge u (crossSideY0 q0 q1 q2)) (rightEdge v (crossSideY1 q0 q1 q2))
    (rightEdge w (crossSideX0 q0 q1 q2)) (rightEdge t (crossSideX1 q0 q1 q2)) .centre

def crossLeftFill (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : Actual⁽ᵖᵖ⁾
    (leftAt⁽ᵖᵖ⁾ (crossParams q0 q1 q2))
    (leftEdge (crossY0 q0 q1 q2) (crossSideY0 q0 q1 q2))
    (leftEdge (crossY1 q0 q1 q2) (crossSideY1 q0 q1 q2))
    (leftEdge (crossX0 q0 q1 q2) (crossSideX0 q0 q1 q2))
    (leftEdge (crossX1 q0 q1 q2) (crossSideX1 q0 q1 q2)) ≔
  let u ≔ crossY0 q0 q1 q2 in let v ≔ crossY1 q0 q1 q2 in
  let w ≔ crossX0 q0 q1 q2 in let t ≔ crossX1 q0 q1 q2 in
  squareActual (longLeft (u .r0)) (longLeft (u .r1)) (longLeft (v .r0)) (longLeft (v .r1))
    (rel longLeft (u .r2)) (rel longLeft (v .r2)) (rel longLeft (w .r2)) (rel longLeft (t .r2))
    (leftAt⁽ᵖᵖ⁾ (crossParams q0 q1 q2))
    (encodeStep (u .r0) (u .z0) .ll) (encodeStep (u .r1) (u .z1) .ll)
    (encodeStep (v .r0) (v .z0) .ll) (encodeStep (v .r1) (v .z1) .ll)
    (leftEdge u (crossSideY0 q0 q1 q2)) (leftEdge v (crossSideY1 q0 q1 q2))
    (leftEdge w (crossSideX0 q0 q1 q2)) (leftEdge t (crossSideX1 q0 q1 q2)) .centre

def SpecInput (p : SpecState) : Type ≔ ChildInput (s0 ≔ p .s0, s1 ≔ p .s1, s2 ≔ p .s2,
  z0 ≔ (transfer (p .s0 .A) (p .s0 .B) (p .s0 .e) (p .s0 .Af), transferCompare (p .s0 .A) (p .s0 .B) (p .s0 .e) (p .s0 .Af)),
  z1 ≔ (transfer (p .s1 .A) (p .s1 .B) (p .s1 .e) (p .s1 .Af), transferCompare (p .s1 .A) (p .s1 .B) (p .s1 .e) (p .s1 .Af)))

def specChild (p : SpecState) (b : SpecInput p) : ForwardState ≔ childState (p .s0) (p .s1) (p .s2) (b .fst) (b .snd)

def childSideState (q : SquareState) (b0 : ChildInput (q .r0)) (b1 : ChildInput (q .r1)) (b2 : Br ChildInput (q .r2) b0 b1) : RelativeState ≔ (
  s0 ≔ longChild (q .r0) b0, s1 ≔ longChild (q .r1) b1, s2 ≔ rel longChild (q .r2) b2,
  z0 ≔ encodeStep (q .r0) (q .z0) .li b0, z1 ≔ encodeStep (q .r1) (q .z1) .li b1)

def childSideFill (q : SquareState) (w : squareType q) (b0 : ChildInput (q .r0)) (b1 : ChildInput (q .r1)) (b2 : Br ChildInput (q .r2) b0 b1)
  : RelativeFibre (childSideState q b0 b1 b2) ≔ (rel encodeStep (q .r2) w) .li b2

{` All child parameters are taken from the same selected cube of inputs. `}
def crossChild (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  (b00 : ChildInput ((crossY0 q0 q1 q2) .r0)) (b01 : ChildInput ((crossY0 q0 q1 q2) .r1))
  (b10 : ChildInput ((crossY1 q0 q1 q2) .r0)) (b11 : ChildInput ((crossY1 q0 q1 q2) .r1))
  (b02 : Br ChildInput ((crossY0 q0 q1 q2) .r2) b00 b01)
  (b12 : Br ChildInput ((crossY1 q0 q1 q2) .r2) b10 b11)
  (b20 : Br ChildInput ((crossX0 q0 q1 q2) .r2) b00 b10)
  (b21 : Br ChildInput ((crossX1 q0 q1 q2) .r2) b01 b11)
  (b22 : SpecInput⁽ᵖᵖ⁾ (crossParams q0 q1 q2) b02 b12 b20 b21)
  : SquareState ≔
  let u ≔ crossY0 q0 q1 q2 in let v ≔ crossY1 q0 q1 q2 in
  let w ≔ crossX0 q0 q1 q2 in let t ≔ crossX1 q0 q1 q2 in
  (r0 ≔ childSideState u b00 b01 b02,
   r1 ≔ childSideState v b10 b11 b12,
   r2 ≔ (s0 ≔ rel longChild (w .r2) b20, s1 ≔ rel longChild (t .r2) b21,
     s2 ≔ sym (specChild⁽ᵖᵖ⁾ (crossParams q0 q1 q2) b22),
     z0 ≔ childSideFill w (crossSideX0 q0 q1 q2) b00 b10 b20,
     z1 ≔ childSideFill t (crossSideX1 q0 q1 q2) b01 b11 b21),
   z0 ≔ childSideFill u (crossSideY0 q0 q1 q2) b00 b01 b02,
   z1 ≔ childSideFill v (crossSideY1 q0 q1 q2) b10 b11 b12)
