import "../boundary/compatible_sections"
import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../foundations/contraction"
import "../comparison/forward"
import "../boundary/hereditary_inhabitance"
import "../boundary/hereditary_assembly"

def long_right_fill (r0 r1 : RelativeState) (r2 : Br RelativeState r0 r1)
  (z0 : RelativeFibre r0) (z1 : RelativeFibre r1)
  : Br Actual (rel long_right r2) (encode_step r0 z0 .lr)
      (encode_step r1 z1 .lr)
  ≔ total_actual_bridge_by_rel (long_right r0) (long_right r1)
      (rel long_right r2) (encode_step r0 z0 .lr) (encode_step r1 z1 .lr)
      .centre

def long_left_fill (r0 r1 : RelativeState) (r2 : Br RelativeState r0 r1)
  (z0 : RelativeFibre r0) (z1 : RelativeFibre r1)
  : Br Actual (rel long_left r2) (encode_step r0 z0 .ll)
      (encode_step r1 z1 .ll)
  ≔ total_actual_bridge_by_rel (long_left r0) (long_left r1)
      (rel long_left r2) (encode_step r0 z0 .ll) (encode_step r1 z1 .ll)
      .centre

def long_child_fill (r0 r1 : RelativeState) (r2 : Br RelativeState r0 r1)
  (z0 : RelativeFibre r0) (z1 : RelativeFibre r1) (b0 : ChildInput r0)
  (b1 : ChildInput r1) (b2 : Br ChildInput r2 b0 b1)
  : Br ForwardFibre (rel long_child r2 b2) (encode_step r0 z0 .li b0)
      (encode_step r1 z1 .li b1)
  ≔ canonical
      (s0 ≔ long_child r0 b0,
       s1 ≔ long_child r1 b1,
       s2 ≔ rel long_child r2 b2,
       z0 ≔ encode_step r0 z0 .li b0,
       z1 ≔ encode_step r1 z1 .li b1)

def step_bridge_fill (r0 r1 : RelativeState) (r2 : Br RelativeState r0 r1)
  (z0 : RelativeFibre r0) (z1 : RelativeFibre r1)
  : Br Step r2 (encode_step r0 z0) (encode_step r1 z1)
  ≔ (
  lr ≔ long_right_fill r0 r1 r2 z0 z1,
  ll ≔ long_left_fill r0 r1 r2 z0 z1,
  li ≔ b ⤇ long_child_fill r0 r1 r2 z0 z1 b.0 b.1 b.2)

def SquareState : Type ≔ sig (
  r0 : RelativeState,
  r1 : RelativeState,
  r2 : Br RelativeState r0 r1,
  z0 : RelativeFibre r0,
  z1 : RelativeFibre r1 )

def SquareType (q : SquareState) : Type
  ≔ Br RelativeFibre (q .r2) (q .z0) (q .z1)

def swap_square (q : SquareState) : SquareState ≔ (
  r0 ≔ (
    s0 ≔ q .r0 .s0,
    s1 ≔ q .r1 .s0,
    s2 ≔ q .r2 .s0,
    z0 ≔ q .r0 .z0,
    z1 ≔ q .r1 .z0),
  r1 ≔ (
    s0 ≔ q .r0 .s1,
    s1 ≔ q .r1 .s1,
    s2 ≔ q .r2 .s1,
    z0 ≔ q .r0 .z1,
    z1 ≔ q .r1 .z1),
  r2 ≔ (
    s0 ≔ q .r0 .s2,
    s1 ≔ q .r1 .s2,
    s2 ≔ sym (q .r2 .s2),
    z0 ≔ q .z0,
    z1 ≔ q .z1),
  z0 ≔ q .r2 .z0,
  z1 ≔ q .r2 .z1)

def square_swap (q : SquareState) (w : SquareType q)
  : SquareType (swap_square q)
  ≔ sym w

def swap_twice (q : SquareState)
  : eq SquareState (swap_square (swap_square q)) q
  ≔ rfl.

def first_step (q : SquareState)
  : Br Step (q .r2) (encode_step (q .r0) (q .z0))
      (encode_step (q .r1) (q .z1))
  ≔ step_bridge_fill (q .r0) (q .r1) (q .r2) (q .z0) (q .z1)

def second_step (q : SquareState)
  : Br Step ((swap_square q) .r2)
      (encode_step ((swap_square q) .r0) ((swap_square q) .z0))
      (encode_step ((swap_square q) .r1) ((swap_square q) .z1))
  ≔ first_step (swap_square q)

{` A cube of SquareStates supplies the four side faces, not the two
distinguished square fillers. Reorient its faces into the third axis. `}
def face_y0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState
  ≔ (r0 ≔ q0 .r0, r1 ≔ q1 .r0, r2 ≔ q2 .r0, z0 ≔ q0 .z0, z1 ≔ q1 .z0)

def face_y1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState
  ≔ (r0 ≔ q0 .r1, r1 ≔ q1 .r1, r2 ≔ q2 .r1, z0 ≔ q0 .z1, z1 ≔ q1 .z1)

def face_x0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState
  ≔ face_y0 (swap_square q0) (swap_square q1) (rel swap_square q2)

def face_x1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1) : SquareState
  ≔ face_y1 (swap_square q0) (swap_square q1) (rel swap_square q2)

def side_y0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareType (face_y0 q0 q1 q2)
  ≔ q2 .z0

def side_y1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareType (face_y1 q0 q1 q2)
  ≔ q2 .z1

def side_x0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareType (face_x0 q0 q1 q2)
  ≔ q2 .r2 .z0

def side_x1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareType (face_x1 q0 q1 q2)
  ≔ q2 .r2 .z1

def cross_y0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareState
  ≔ swap_square (face_y0 q0 q1 q2)

def cross_y1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareState
  ≔ swap_square (face_y1 q0 q1 q2)

def cross_x0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareState
  ≔ swap_square (face_x0 q0 q1 q2)

def cross_x1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareState
  ≔ swap_square (face_x1 q0 q1 q2)

def cross_side_y0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareType (cross_y0 q0 q1 q2)
  ≔ sym (side_y0 q0 q1 q2)

def cross_side_y1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareType (cross_y1 q0 q1 q2)
  ≔ sym (side_y1 q0 q1 q2)

def cross_side_x0 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareType (cross_x0 q0 q1 q2)
  ≔ sym (side_x0 q0 q1 q2)

def cross_side_x1 (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : SquareType (cross_x1 q0 q1 q2)
  ≔ sym (side_x1 q0 q1 q2)

{` Specs do not depend on the fibre endpoints, so we can compute the
third-direction specification without the missing square fillers. `}
def SpecState : Type ≔ sig (
  s0 : ForwardState,
  s1 : ForwardState,
  s2 : Br ForwardState s0 s1 )

def forget_boundary (r : RelativeState) : SpecState ≔ (
  s0 ≔ r .s0,
  s1 ≔ r .s1,
  s2 ≔ r .s2)

def right_at (p : SpecState) : LocalSpec
  ≔ spec_right (p .s0) (p .s1) (p .s2)

def left_at (p : SpecState) : LocalSpec ≔ spec_left (p .s0) (p .s1) (p .s2)

def cross_params (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : Br (Br SpecState) (rel forget_boundary ((cross_y0 q0 q1 q2) .r2))
      (rel forget_boundary ((cross_y1 q0 q1 q2) .r2))
      (rel forget_boundary ((cross_x0 q0 q1 q2) .r2))
      (rel forget_boundary ((cross_x1 q0 q1 q2) .r2))
  ≔ (s0 ≔ sym (q0 .r2 .s2), s1 ≔ sym (q1 .r2 .s2), s2 ≔ (q2 .r2 .s2)⁽³²¹⁾)

def right_edge (q : SquareState) (w : SquareType q)
  : Br Actual (rel right_at (rel forget_boundary (q .r2)))
      (encode_step (q .r0) (q .z0) .lr) (encode_step (q .r1) (q .z1) .lr)
  ≔ (rel encode_step (q .r2) w) .lr

def left_edge (q : SquareState) (w : SquareType q)
  : Br Actual (rel left_at (rel forget_boundary (q .r2)))
      (encode_step (q .r0) (q .z0) .ll) (encode_step (q .r1) (q .z1) .ll)
  ≔ (rel encode_step (q .r2) w) .ll

def cross_right_fill (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : Actual⁽ᵖᵖ⁾ (right_at⁽ᵖᵖ⁾ (cross_params q0 q1 q2))
      (right_edge (cross_y0 q0 q1 q2) (cross_side_y0 q0 q1 q2))
      (right_edge (cross_y1 q0 q1 q2) (cross_side_y1 q0 q1 q2))
      (right_edge (cross_x0 q0 q1 q2) (cross_side_x0 q0 q1 q2))
      (right_edge (cross_x1 q0 q1 q2) (cross_side_x1 q0 q1 q2))
  ≔
  let u ≔ cross_y0 q0 q1 q2 in
  let v ≔ cross_y1 q0 q1 q2 in
  let w ≔ cross_x0 q0 q1 q2 in
  let t ≔ cross_x1 q0 q1 q2 in
  square_actual (long_right (u .r0)) (long_right (u .r1))
    (long_right (v .r0)) (long_right (v .r1)) (rel long_right (u .r2))
    (rel long_right (v .r2)) (rel long_right (w .r2))
    (rel long_right (t .r2)) (right_at⁽ᵖᵖ⁾ (cross_params q0 q1 q2))
    (encode_step (u .r0) (u .z0) .lr) (encode_step (u .r1) (u .z1) .lr)
    (encode_step (v .r0) (v .z0) .lr) (encode_step (v .r1) (v .z1) .lr)
    (right_edge u (cross_side_y0 q0 q1 q2))
    (right_edge v (cross_side_y1 q0 q1 q2))
    (right_edge w (cross_side_x0 q0 q1 q2))
    (right_edge t (cross_side_x1 q0 q1 q2)) .centre

def cross_left_fill (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  : Actual⁽ᵖᵖ⁾ (left_at⁽ᵖᵖ⁾ (cross_params q0 q1 q2))
      (left_edge (cross_y0 q0 q1 q2) (cross_side_y0 q0 q1 q2))
      (left_edge (cross_y1 q0 q1 q2) (cross_side_y1 q0 q1 q2))
      (left_edge (cross_x0 q0 q1 q2) (cross_side_x0 q0 q1 q2))
      (left_edge (cross_x1 q0 q1 q2) (cross_side_x1 q0 q1 q2))
  ≔
  let u ≔ cross_y0 q0 q1 q2 in
  let v ≔ cross_y1 q0 q1 q2 in
  let w ≔ cross_x0 q0 q1 q2 in
  let t ≔ cross_x1 q0 q1 q2 in
  square_actual (long_left (u .r0)) (long_left (u .r1)) (long_left (v .r0))
    (long_left (v .r1)) (rel long_left (u .r2)) (rel long_left (v .r2))
    (rel long_left (w .r2)) (rel long_left (t .r2))
    (left_at⁽ᵖᵖ⁾ (cross_params q0 q1 q2)) (encode_step (u .r0) (u .z0) .ll)
    (encode_step (u .r1) (u .z1) .ll) (encode_step (v .r0) (v .z0) .ll)
    (encode_step (v .r1) (v .z1) .ll)
    (left_edge u (cross_side_y0 q0 q1 q2))
    (left_edge v (cross_side_y1 q0 q1 q2))
    (left_edge w (cross_side_x0 q0 q1 q2))
    (left_edge t (cross_side_x1 q0 q1 q2)) .centre

def SpecInput (p : SpecState) : Type
  ≔ ChildInput
      (s0 ≔ p .s0,
       s1 ≔ p .s1,
       s2 ≔ p .s2,
       z0 ≔ (
         transfer (p .s0 .A) (p .s0 .B) (p .s0 .e) (p .s0 .Af),
         transfer_compare (p .s0 .A) (p .s0 .B) (p .s0 .e) (p .s0 .Af)),
       z1 ≔ (
         transfer (p .s1 .A) (p .s1 .B) (p .s1 .e) (p .s1 .Af),
         transfer_compare (p .s1 .A) (p .s1 .B) (p .s1 .e) (p .s1 .Af)))

def spec_child (p : SpecState) (b : SpecInput p) : ForwardState
  ≔ child_state (p .s0) (p .s1) (p .s2) (b .fst) (b .snd)

def child_side_state (q : SquareState) (b0 : ChildInput (q .r0))
  (b1 : ChildInput (q .r1)) (b2 : Br ChildInput (q .r2) b0 b1)
  : RelativeState
  ≔ (
  s0 ≔ long_child (q .r0) b0,
  s1 ≔ long_child (q .r1) b1,
  s2 ≔ rel long_child (q .r2) b2,
  z0 ≔ encode_step (q .r0) (q .z0) .li b0,
  z1 ≔ encode_step (q .r1) (q .z1) .li b1)

def child_side_fill (q : SquareState) (w : SquareType q)
  (b0 : ChildInput (q .r0)) (b1 : ChildInput (q .r1))
  (b2 : Br ChildInput (q .r2) b0 b1)
  : RelativeFibre (child_side_state q b0 b1 b2)
  ≔ (rel encode_step (q .r2) w) .li b2

{` All child parameters are taken from the same selected cube of inputs. `}
def cross_child (q0 q1 : SquareState) (q2 : Br SquareState q0 q1)
  (b00 : ChildInput ((cross_y0 q0 q1 q2) .r0))
  (b01 : ChildInput ((cross_y0 q0 q1 q2) .r1))
  (b10 : ChildInput ((cross_y1 q0 q1 q2) .r0))
  (b11 : ChildInput ((cross_y1 q0 q1 q2) .r1))
  (b02 : Br ChildInput ((cross_y0 q0 q1 q2) .r2) b00 b01)
  (b12 : Br ChildInput ((cross_y1 q0 q1 q2) .r2) b10 b11)
  (b20 : Br ChildInput ((cross_x0 q0 q1 q2) .r2) b00 b10)
  (b21 : Br ChildInput ((cross_x1 q0 q1 q2) .r2) b01 b11)
  (b22 : SpecInput⁽ᵖᵖ⁾ (cross_params q0 q1 q2) b02 b12 b20 b21)
  : SquareState
  ≔
  let u ≔ cross_y0 q0 q1 q2 in
  let v ≔ cross_y1 q0 q1 q2 in
  let w ≔ cross_x0 q0 q1 q2 in
  let t ≔ cross_x1 q0 q1 q2 in
  (r0 ≔ child_side_state u b00 b01 b02,
   r1 ≔ child_side_state v b10 b11 b12,
   r2 ≔ (
     s0 ≔ rel long_child (w .r2) b20,
     s1 ≔ rel long_child (t .r2) b21,
     s2 ≔ sym (spec_child⁽ᵖᵖ⁾ (cross_params q0 q1 q2) b22),
     z0 ≔ child_side_fill w (cross_side_x0 q0 q1 q2) b00 b10 b20,
     z1 ≔ child_side_fill t (cross_side_x1 q0 q1 q2) b01 b11 b21),
   z0 ≔ child_side_fill u (cross_side_y0 q0 q1 q2) b00 b01 b02,
   z1 ≔ child_side_fill v (cross_side_y1 q0 q1 q2) b10 b11 b12)
