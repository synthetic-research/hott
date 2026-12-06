import "../foundations/outer_fragment"
import "../boundary/compatible_sections"
import "../comparison/backward_specs"
import "../boundary/hereditary_inhabitance"
import "../comparison/backward"
import "forward_direction_fill"

{` Checkpoint XVI candidate: reverse observation packages, not a complete
square. Checked with pinned Narya in checkpoint XVI. `}

def back_long_right_fill (r0 r1 : BackRelativeState)
  (r2 : Br BackRelativeState r0 r1) (z0 : BackRelative r0)
  (z1 : BackRelative r1)
  : Br Actual (rel back_right r2) (encode_back r0 z0 .lr)
      (encode_back r1 z1 .lr)
  ≔ total_actual_bridge_by_rel (back_right r0) (back_right r1)
      (rel back_right r2) (encode_back r0 z0 .lr) (encode_back r1 z1 .lr)
      .centre

def back_long_left_fill (r0 r1 : BackRelativeState)
  (r2 : Br BackRelativeState r0 r1) (z0 : BackRelative r0)
  (z1 : BackRelative r1)
  : Br Actual (rel back_left r2) (encode_back r0 z0 .ll)
      (encode_back r1 z1 .ll)
  ≔ total_actual_bridge_by_rel (back_left r0) (back_left r1)
      (rel back_left r2) (encode_back r0 z0 .ll) (encode_back r1 z1 .ll)
      .centre

def BackSquareState : Type ≔ sig (
  r0 : BackRelativeState,
  r1 : BackRelativeState,
  r2 : Br BackRelativeState r0 r1,
  z0 : BackRelative r0,
  z1 : BackRelative r1 )

def BackSquareType (q : BackSquareState) : Type
  ≔ Br BackRelative (q .r2) (q .z0) (q .z1)

def back_swap_square (q : BackSquareState) : BackSquareState ≔ (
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

def back_square_swap (q : BackSquareState) (w : BackSquareType q)
  : BackSquareType (back_swap_square q)
  ≔ sym w

def back_swap_twice (q : BackSquareState)
  : eq BackSquareState (back_swap_square (back_swap_square q)) q
  ≔ rfl.

def back_face_y0 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareState
  ≔ (r0 ≔ q0 .r0, r1 ≔ q1 .r0, r2 ≔ q2 .r0, z0 ≔ q0 .z0, z1 ≔ q1 .z0)

def back_face_y1 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareState
  ≔ (r0 ≔ q0 .r1, r1 ≔ q1 .r1, r2 ≔ q2 .r1, z0 ≔ q0 .z1, z1 ≔ q1 .z1)

def back_face_x0 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareState
  ≔ back_face_y0 (back_swap_square q0) (back_swap_square q1)
      (rel back_swap_square q2)

def back_face_x1 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareState
  ≔ back_face_y1 (back_swap_square q0) (back_swap_square q1)
      (rel back_swap_square q2)

def back_side_y0 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareType (back_face_y0 q0 q1 q2)
  ≔ q2 .z0

def back_side_y1 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareType (back_face_y1 q0 q1 q2)
  ≔ q2 .z1

def back_side_x0 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareType (back_face_x0 q0 q1 q2)
  ≔ q2 .r2 .z0

def back_side_x1 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareType (back_face_x1 q0 q1 q2)
  ≔ q2 .r2 .z1

def back_cross_y0 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareState
  ≔ back_swap_square (back_face_y0 q0 q1 q2)

def back_cross_y1 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareState
  ≔ back_swap_square (back_face_y1 q0 q1 q2)

def back_cross_x0 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareState
  ≔ back_swap_square (back_face_x0 q0 q1 q2)

def back_cross_x1 (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : BackSquareState
  ≔ back_swap_square (back_face_x1 q0 q1 q2)

def back_cross_side_y0 (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1)
  : BackSquareType (back_cross_y0 q0 q1 q2)
  ≔ sym (back_side_y0 q0 q1 q2)

def back_cross_side_y1 (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1)
  : BackSquareType (back_cross_y1 q0 q1 q2)
  ≔ sym (back_side_y1 q0 q1 q2)

def back_cross_side_x0 (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1)
  : BackSquareType (back_cross_x0 q0 q1 q2)
  ≔ sym (back_side_x0 q0 q1 q2)

def back_cross_side_x1 (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1)
  : BackSquareType (back_cross_x1 q0 q1 q2)
  ≔ sym (back_side_x1 q0 q1 q2)

{` Specs do not depend on the fibre endpoints, so we can compute the
third-direction specification without the missing square fillers. `}
def BackSpecState : Type ≔ sig (
  s0 : BackState,
  s1 : BackState,
  s2 : Br BackState s0 s1 )

def back_forget_boundary (r : BackRelativeState) : BackSpecState ≔ (
  s0 ≔ r .s0,
  s1 ≔ r .s1,
  s2 ≔ r .s2)

def back_right_at (p : BackSpecState) : LocalSpec
  ≔ reverse_right_spec (p .s0 .A) (p .s1 .A) (p .s0 .B) (p .s1 .B)
      (p .s2 .A) (p .s2 .B) (p .s0 .e) (p .s1 .e) (p .s2 .e) (p .s0 .Bf)
      (p .s1 .Bf) (p .s2 .Bf)

def back_left_at (p : BackSpecState) : LocalSpec
  ≔ reverse_left_spec (p .s0 .A) (p .s1 .A) (p .s0 .B) (p .s1 .B)
      (p .s2 .A) (p .s2 .B) (p .s0 .e) (p .s1 .e) (p .s2 .e) (p .s0 .Bf)
      (p .s1 .Bf) (p .s2 .Bf)

def back_cross_params (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1)
  : Br (Br BackSpecState)
      (rel back_forget_boundary ((back_cross_y0 q0 q1 q2) .r2))
      (rel back_forget_boundary ((back_cross_y1 q0 q1 q2) .r2))
      (rel back_forget_boundary ((back_cross_x0 q0 q1 q2) .r2))
      (rel back_forget_boundary ((back_cross_x1 q0 q1 q2) .r2))
  ≔ (s0 ≔ sym (q0 .r2 .s2), s1 ≔ sym (q1 .r2 .s2), s2 ≔ (q2 .r2 .s2)⁽³²¹⁾)

def back_right_edge (q : BackSquareState) (w : BackSquareType q)
  : Br Actual (rel back_right_at (rel back_forget_boundary (q .r2)))
      (encode_back (q .r0) (q .z0) .lr) (encode_back (q .r1) (q .z1) .lr)
  ≔ (rel encode_back (q .r2) w) .lr

def back_left_edge (q : BackSquareState) (w : BackSquareType q)
  : Br Actual (rel back_left_at (rel back_forget_boundary (q .r2)))
      (encode_back (q .r0) (q .z0) .ll) (encode_back (q .r1) (q .z1) .ll)
  ≔ (rel encode_back (q .r2) w) .ll

def back_cross_right_fill (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1)
  : Actual⁽ᵖᵖ⁾ (back_right_at⁽ᵖᵖ⁾ (back_cross_params q0 q1 q2))
      (back_right_edge (back_cross_y0 q0 q1 q2)
         (back_cross_side_y0 q0 q1 q2))
      (back_right_edge (back_cross_y1 q0 q1 q2)
         (back_cross_side_y1 q0 q1 q2))
      (back_right_edge (back_cross_x0 q0 q1 q2)
         (back_cross_side_x0 q0 q1 q2))
      (back_right_edge (back_cross_x1 q0 q1 q2)
         (back_cross_side_x1 q0 q1 q2))
  ≔
  let u ≔ back_cross_y0 q0 q1 q2 in
  let v ≔ back_cross_y1 q0 q1 q2 in
  let w ≔ back_cross_x0 q0 q1 q2 in
  let t ≔ back_cross_x1 q0 q1 q2 in
  square_actual (back_right (u .r0)) (back_right (u .r1))
    (back_right (v .r0)) (back_right (v .r1)) (rel back_right (u .r2))
    (rel back_right (v .r2)) (rel back_right (w .r2))
    (rel back_right (t .r2))
    (back_right_at⁽ᵖᵖ⁾ (back_cross_params q0 q1 q2))
    (encode_back (u .r0) (u .z0) .lr) (encode_back (u .r1) (u .z1) .lr)
    (encode_back (v .r0) (v .z0) .lr) (encode_back (v .r1) (v .z1) .lr)
    (back_right_edge u (back_cross_side_y0 q0 q1 q2))
    (back_right_edge v (back_cross_side_y1 q0 q1 q2))
    (back_right_edge w (back_cross_side_x0 q0 q1 q2))
    (back_right_edge t (back_cross_side_x1 q0 q1 q2)) .centre

def back_cross_left_fill (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1)
  : Actual⁽ᵖᵖ⁾ (back_left_at⁽ᵖᵖ⁾ (back_cross_params q0 q1 q2))
      (back_left_edge (back_cross_y0 q0 q1 q2)
         (back_cross_side_y0 q0 q1 q2))
      (back_left_edge (back_cross_y1 q0 q1 q2)
         (back_cross_side_y1 q0 q1 q2))
      (back_left_edge (back_cross_x0 q0 q1 q2)
         (back_cross_side_x0 q0 q1 q2))
      (back_left_edge (back_cross_x1 q0 q1 q2)
         (back_cross_side_x1 q0 q1 q2))
  ≔
  let u ≔ back_cross_y0 q0 q1 q2 in
  let v ≔ back_cross_y1 q0 q1 q2 in
  let w ≔ back_cross_x0 q0 q1 q2 in
  let t ≔ back_cross_x1 q0 q1 q2 in
  square_actual (back_left (u .r0)) (back_left (u .r1)) (back_left (v .r0))
    (back_left (v .r1)) (rel back_left (u .r2)) (rel back_left (v .r2))
    (rel back_left (w .r2)) (rel back_left (t .r2))
    (back_left_at⁽ᵖᵖ⁾ (back_cross_params q0 q1 q2))
    (encode_back (u .r0) (u .z0) .ll) (encode_back (u .r1) (u .z1) .ll)
    (encode_back (v .r0) (v .z0) .ll) (encode_back (v .r1) (v .z1) .ll)
    (back_left_edge u (back_cross_side_y0 q0 q1 q2))
    (back_left_edge v (back_cross_side_y1 q0 q1 q2))
    (back_left_edge w (back_cross_side_x0 q0 q1 q2))
    (back_left_edge t (back_cross_side_x1 q0 q1 q2)) .centre

{` Both longitudinal directions select observation packages independently of
the child-section problem. The full reverse square is not defined here. `}
def back_first_right (q : BackSquareState)
  : Br Actual (rel back_right (q .r2)) (encode_back (q .r0) (q .z0) .lr)
      (encode_back (q .r1) (q .z1) .lr)
  ≔ back_long_right_fill (q .r0) (q .r1) (q .r2) (q .z0) (q .z1)

def back_first_left (q : BackSquareState)
  : Br Actual (rel back_left (q .r2)) (encode_back (q .r0) (q .z0) .ll)
      (encode_back (q .r1) (q .z1) .ll)
  ≔ back_long_left_fill (q .r0) (q .r1) (q .r2) (q .z0) (q .z1)

def back_second_right (q : BackSquareState)
  : Br Actual (rel back_right ((back_swap_square q) .r2))
      (encode_back ((back_swap_square q) .r0) ((back_swap_square q) .z0)
         .lr)
      (encode_back ((back_swap_square q) .r1) ((back_swap_square q) .z1)
         .lr)
  ≔ back_first_right (back_swap_square q)

def back_second_left (q : BackSquareState)
  : Br Actual (rel back_left ((back_swap_square q) .r2))
      (encode_back ((back_swap_square q) .r0) ((back_swap_square q) .z0)
         .ll)
      (encode_back ((back_swap_square q) .r1) ((back_swap_square q) .z1)
         .ll)
  ≔ back_first_left (back_swap_square q)

