import "../foundations/outer_fragment"
import "../boundary/compatible_sections"
import "../comparison/backward_specs"
import "../boundary/hereditary_inhabitance"
import "../comparison/backward"
import "forward_direction_fill"

{` Checkpoint XVI candidate: backward observation packages, not a complete
square. Checked with pinned Narya in checkpoint XVI. `}

def backward_right_fill (r0 r1 : BackwardBoundary)
  (r2 : Br BackwardBoundary r0 r1) (z0 : BackwardBoundaryFibre r0)
  (z1 : BackwardBoundaryFibre r1)
  : Br CompatibleSection (rel backward_right r2)
      (backward_observations r0 z0 .right)
      (backward_observations r1 z1 .right)
  ≔ hereditary_compatible_section_bridge_by_rel (backward_right r0)
      (backward_right r1) (rel backward_right r2)
      (backward_observations r0 z0 .right)
      (backward_observations r1 z1 .right) .centre

def backward_left_fill (r0 r1 : BackwardBoundary)
  (r2 : Br BackwardBoundary r0 r1) (z0 : BackwardBoundaryFibre r0)
  (z1 : BackwardBoundaryFibre r1)
  : Br CompatibleSection (rel backward_left r2)
      (backward_observations r0 z0 .left)
      (backward_observations r1 z1 .left)
  ≔ hereditary_compatible_section_bridge_by_rel (backward_left r0)
      (backward_left r1) (rel backward_left r2)
      (backward_observations r0 z0 .left)
      (backward_observations r1 z1 .left) .centre

def BackwardSquareState : Type ≔ sig (
  r0 : BackwardBoundary,
  r1 : BackwardBoundary,
  r2 : Br BackwardBoundary r0 r1,
  z0 : BackwardBoundaryFibre r0,
  z1 : BackwardBoundaryFibre r1 )

def BackwardSquareType (q : BackwardSquareState) : Type
  ≔ Br BackwardBoundaryFibre (q .r2) (q .z0) (q .z1)

def backward_swap_square (q : BackwardSquareState) : BackwardSquareState
  ≔ (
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

def backward_square_swap (q : BackwardSquareState)
  (w : BackwardSquareType q)
  : BackwardSquareType (backward_swap_square q)
  ≔ sym w

def backward_swap_twice (q : BackwardSquareState)
  : eq BackwardSquareState (backward_swap_square (backward_swap_square q))
      q
  ≔ rfl.

def backward_face_y0 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareState
  ≔ (r0 ≔ q0 .r0, r1 ≔ q1 .r0, r2 ≔ q2 .r0, z0 ≔ q0 .z0, z1 ≔ q1 .z0)

def backward_face_y1 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareState
  ≔ (r0 ≔ q0 .r1, r1 ≔ q1 .r1, r2 ≔ q2 .r1, z0 ≔ q0 .z1, z1 ≔ q1 .z1)

def backward_face_x0 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareState
  ≔ backward_face_y0 (backward_swap_square q0) (backward_swap_square q1)
      (rel backward_swap_square q2)

def backward_face_x1 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareState
  ≔ backward_face_y1 (backward_swap_square q0) (backward_swap_square q1)
      (rel backward_swap_square q2)

def backward_side_y0 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareType (backward_face_y0 q0 q1 q2)
  ≔ q2 .z0

def backward_side_y1 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareType (backward_face_y1 q0 q1 q2)
  ≔ q2 .z1

def backward_side_x0 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareType (backward_face_x0 q0 q1 q2)
  ≔ q2 .r2 .z0

def backward_side_x1 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareType (backward_face_x1 q0 q1 q2)
  ≔ q2 .r2 .z1

def backward_cross_y0 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareState
  ≔ backward_swap_square (backward_face_y0 q0 q1 q2)

def backward_cross_y1 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareState
  ≔ backward_swap_square (backward_face_y1 q0 q1 q2)

def backward_cross_x0 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareState
  ≔ backward_swap_square (backward_face_x0 q0 q1 q2)

def backward_cross_x1 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareState
  ≔ backward_swap_square (backward_face_x1 q0 q1 q2)

def backward_cross_side_y0 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareType (backward_cross_y0 q0 q1 q2)
  ≔ sym (backward_side_y0 q0 q1 q2)

def backward_cross_side_y1 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareType (backward_cross_y1 q0 q1 q2)
  ≔ sym (backward_side_y1 q0 q1 q2)

def backward_cross_side_x0 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareType (backward_cross_x0 q0 q1 q2)
  ≔ sym (backward_side_x0 q0 q1 q2)

def backward_cross_side_x1 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : BackwardSquareType (backward_cross_x1 q0 q1 q2)
  ≔ sym (backward_side_x1 q0 q1 q2)

{` Specs do not depend on the fibre endpoints, so we can compute the
third-direction specification without the missing square fillers. `}
def BackwardSpecState : Type ≔ sig (
  s0 : BackwardState,
  s1 : BackwardState,
  s2 : Br BackwardState s0 s1 )

def backward_forget_boundary (r : BackwardBoundary) : BackwardSpecState ≔ (
  s0 ≔ r .s0,
  s1 ≔ r .s1,
  s2 ≔ r .s2)

def backward_right_at (p : BackwardSpecState) : SectionSpec
  ≔ backward_right_spec (p .s0 .A) (p .s1 .A) (p .s0 .B) (p .s1 .B)
      (p .s2 .A) (p .s2 .B) (p .s0 .e) (p .s1 .e) (p .s2 .e) (p .s0 .Bf)
      (p .s1 .Bf) (p .s2 .Bf)

def backward_left_at (p : BackwardSpecState) : SectionSpec
  ≔ backward_left_spec (p .s0 .A) (p .s1 .A) (p .s0 .B) (p .s1 .B)
      (p .s2 .A) (p .s2 .B) (p .s0 .e) (p .s1 .e) (p .s2 .e) (p .s0 .Bf)
      (p .s1 .Bf) (p .s2 .Bf)

def backward_cross_params (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : Br (Br BackwardSpecState)
      (rel backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r2))
      (rel backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r2))
      (rel backward_forget_boundary ((backward_cross_x0 q0 q1 q2) .r2))
      (rel backward_forget_boundary ((backward_cross_x1 q0 q1 q2) .r2))
  ≔ (s0 ≔ sym (q0 .r2 .s2), s1 ≔ sym (q1 .r2 .s2), s2 ≔ (q2 .r2 .s2)⁽³²¹⁾)

def backward_right_edge (q : BackwardSquareState)
  (w : BackwardSquareType q)
  : Br CompatibleSection
      (rel backward_right_at (rel backward_forget_boundary (q .r2)))
      (backward_observations (q .r0) (q .z0) .right)
      (backward_observations (q .r1) (q .z1) .right)
  ≔ (rel backward_observations (q .r2) w) .right

def backward_left_edge (q : BackwardSquareState) (w : BackwardSquareType q)
  : Br CompatibleSection
      (rel backward_left_at (rel backward_forget_boundary (q .r2)))
      (backward_observations (q .r0) (q .z0) .left)
      (backward_observations (q .r1) (q .z1) .left)
  ≔ (rel backward_observations (q .r2) w) .left

def backward_cross_right_fill (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : CompatibleSection⁽ᵖᵖ⁾
      (backward_right_at⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2))
      (backward_right_edge (backward_cross_y0 q0 q1 q2)
         (backward_cross_side_y0 q0 q1 q2))
      (backward_right_edge (backward_cross_y1 q0 q1 q2)
         (backward_cross_side_y1 q0 q1 q2))
      (backward_right_edge (backward_cross_x0 q0 q1 q2)
         (backward_cross_side_x0 q0 q1 q2))
      (backward_right_edge (backward_cross_x1 q0 q1 q2)
         (backward_cross_side_x1 q0 q1 q2))
  ≔
  let u ≔ backward_cross_y0 q0 q1 q2 in
  let v ≔ backward_cross_y1 q0 q1 q2 in
  let w ≔ backward_cross_x0 q0 q1 q2 in
  let t ≔ backward_cross_x1 q0 q1 q2 in
  square_compatible_section (backward_right (u .r0))
    (backward_right (u .r1)) (backward_right (v .r0))
    (backward_right (v .r1)) (rel backward_right (u .r2))
    (rel backward_right (v .r2)) (rel backward_right (w .r2))
    (rel backward_right (t .r2))
    (backward_right_at⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2))
    (backward_observations (u .r0) (u .z0) .right)
    (backward_observations (u .r1) (u .z1) .right)
    (backward_observations (v .r0) (v .z0) .right)
    (backward_observations (v .r1) (v .z1) .right)
    (backward_right_edge u (backward_cross_side_y0 q0 q1 q2))
    (backward_right_edge v (backward_cross_side_y1 q0 q1 q2))
    (backward_right_edge w (backward_cross_side_x0 q0 q1 q2))
    (backward_right_edge t (backward_cross_side_x1 q0 q1 q2)) .centre

def backward_cross_left_fill (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : CompatibleSection⁽ᵖᵖ⁾
      (backward_left_at⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2))
      (backward_left_edge (backward_cross_y0 q0 q1 q2)
         (backward_cross_side_y0 q0 q1 q2))
      (backward_left_edge (backward_cross_y1 q0 q1 q2)
         (backward_cross_side_y1 q0 q1 q2))
      (backward_left_edge (backward_cross_x0 q0 q1 q2)
         (backward_cross_side_x0 q0 q1 q2))
      (backward_left_edge (backward_cross_x1 q0 q1 q2)
         (backward_cross_side_x1 q0 q1 q2))
  ≔
  let u ≔ backward_cross_y0 q0 q1 q2 in
  let v ≔ backward_cross_y1 q0 q1 q2 in
  let w ≔ backward_cross_x0 q0 q1 q2 in
  let t ≔ backward_cross_x1 q0 q1 q2 in
  square_compatible_section (backward_left (u .r0)) (backward_left (u .r1))
    (backward_left (v .r0)) (backward_left (v .r1))
    (rel backward_left (u .r2)) (rel backward_left (v .r2))
    (rel backward_left (w .r2)) (rel backward_left (t .r2))
    (backward_left_at⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2))
    (backward_observations (u .r0) (u .z0) .left)
    (backward_observations (u .r1) (u .z1) .left)
    (backward_observations (v .r0) (v .z0) .left)
    (backward_observations (v .r1) (v .z1) .left)
    (backward_left_edge u (backward_cross_side_y0 q0 q1 q2))
    (backward_left_edge v (backward_cross_side_y1 q0 q1 q2))
    (backward_left_edge w (backward_cross_side_x0 q0 q1 q2))
    (backward_left_edge t (backward_cross_side_x1 q0 q1 q2)) .centre

{` Both longitudinal directions select observation packages independently of
the child-section problem. The full backward square is not defined here. `}
def backward_first_right (q : BackwardSquareState)
  : Br CompatibleSection (rel backward_right (q .r2))
      (backward_observations (q .r0) (q .z0) .right)
      (backward_observations (q .r1) (q .z1) .right)
  ≔ backward_right_fill (q .r0) (q .r1) (q .r2) (q .z0) (q .z1)

def backward_first_left (q : BackwardSquareState)
  : Br CompatibleSection (rel backward_left (q .r2))
      (backward_observations (q .r0) (q .z0) .left)
      (backward_observations (q .r1) (q .z1) .left)
  ≔ backward_left_fill (q .r0) (q .r1) (q .r2) (q .z0) (q .z1)

def backward_second_right (q : BackwardSquareState)
  : Br CompatibleSection
      (rel backward_right ((backward_swap_square q) .r2))
      (backward_observations ((backward_swap_square q) .r0)
         ((backward_swap_square q) .z0) .right)
      (backward_observations ((backward_swap_square q) .r1)
         ((backward_swap_square q) .z1) .right)
  ≔ backward_first_right (backward_swap_square q)

def backward_second_left (q : BackwardSquareState)
  : Br CompatibleSection (rel backward_left ((backward_swap_square q) .r2))
      (backward_observations ((backward_swap_square q) .r0)
         ((backward_swap_square q) .z0) .left)
      (backward_observations ((backward_swap_square q) .r1)
         ((backward_swap_square q) .z1) .left)
  ≔ backward_first_left (backward_swap_square q)

