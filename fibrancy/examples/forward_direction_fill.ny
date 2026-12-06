import "../boundary/compatible_sections"
import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../foundations/contraction"
import "../comparison/forward"
import "../boundary/hereditary_inhabitance"
import "../boundary/hereditary_assembly"

def forward_right_fill (r0 r1 : ForwardBoundary)
  (r2 : Br ForwardBoundary r0 r1) (z0 : ForwardBoundaryFibre r0)
  (z1 : ForwardBoundaryFibre r1)
  : Br CompatibleSection (rel forward_right r2)
      (forward_observations r0 z0 .right)
      (forward_observations r1 z1 .right)
  ≔ hereditary_compatible_section_bridge_by_rel (forward_right r0)
      (forward_right r1) (rel forward_right r2)
      (forward_observations r0 z0 .right)
      (forward_observations r1 z1 .right) .centre

def forward_left_fill (r0 r1 : ForwardBoundary)
  (r2 : Br ForwardBoundary r0 r1) (z0 : ForwardBoundaryFibre r0)
  (z1 : ForwardBoundaryFibre r1)
  : Br CompatibleSection (rel forward_left r2)
      (forward_observations r0 z0 .left) (forward_observations r1 z1 .left)
  ≔ hereditary_compatible_section_bridge_by_rel (forward_left r0)
      (forward_left r1) (rel forward_left r2)
      (forward_observations r0 z0 .left) (forward_observations r1 z1 .left)
      .centre

def forward_child_fill (r0 r1 : ForwardBoundary)
  (r2 : Br ForwardBoundary r0 r1) (z0 : ForwardBoundaryFibre r0)
  (z1 : ForwardBoundaryFibre r1) (b0 : ForwardChildInput r0)
  (b1 : ForwardChildInput r1) (b2 : Br ForwardChildInput r2 b0 b1)
  : Br ForwardFibre (rel forward_child r2 b2)
      (forward_observations r0 z0 .children b0)
      (forward_observations r1 z1 .children b1)
  ≔ fill_forward_boundary
      (s0 ≔ forward_child r0 b0,
       s1 ≔ forward_child r1 b1,
       s2 ≔ rel forward_child r2 b2,
       z0 ≔ forward_observations r0 z0 .children b0,
       z1 ≔ forward_observations r1 z1 .children b1)

def forward_observations_bridge_fill (r0 r1 : ForwardBoundary)
  (r2 : Br ForwardBoundary r0 r1) (z0 : ForwardBoundaryFibre r0)
  (z1 : ForwardBoundaryFibre r1)
  : Br ForwardObservations r2 (forward_observations r0 z0)
      (forward_observations r1 z1)
  ≔ (
  right ≔ forward_right_fill r0 r1 r2 z0 z1,
  left ≔ forward_left_fill r0 r1 r2 z0 z1,
  children ≔ b ⤇ forward_child_fill r0 r1 r2 z0 z1 b.0 b.1 b.2)

def ForwardSquareState : Type ≔ sig (
  r0 : ForwardBoundary,
  r1 : ForwardBoundary,
  r2 : Br ForwardBoundary r0 r1,
  z0 : ForwardBoundaryFibre r0,
  z1 : ForwardBoundaryFibre r1 )

def ForwardSquareType (q : ForwardSquareState) : Type
  ≔ Br ForwardBoundaryFibre (q .r2) (q .z0) (q .z1)

def forward_swap_square (q : ForwardSquareState) : ForwardSquareState ≔ (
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

def forward_square_swap (q : ForwardSquareState) (w : ForwardSquareType q)
  : ForwardSquareType (forward_swap_square q)
  ≔ sym w

def forward_swap_twice (q : ForwardSquareState)
  : eq ForwardSquareState (forward_swap_square (forward_swap_square q)) q
  ≔ rfl.

def forward_first_observations (q : ForwardSquareState)
  : Br ForwardObservations (q .r2) (forward_observations (q .r0) (q .z0))
      (forward_observations (q .r1) (q .z1))
  ≔ forward_observations_bridge_fill (q .r0) (q .r1) (q .r2) (q .z0)
      (q .z1)

def forward_second_observations (q : ForwardSquareState)
  : Br ForwardObservations ((forward_swap_square q) .r2)
      (forward_observations ((forward_swap_square q) .r0)
         ((forward_swap_square q) .z0))
      (forward_observations ((forward_swap_square q) .r1)
         ((forward_swap_square q) .z1))
  ≔ forward_first_observations (forward_swap_square q)

{` A cube of SquareStates supplies the four side faces, not the two
distinguished square fillers. Reorient its faces into the third axis. `}
def forward_face_y0 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareState
  ≔ (r0 ≔ q0 .r0, r1 ≔ q1 .r0, r2 ≔ q2 .r0, z0 ≔ q0 .z0, z1 ≔ q1 .z0)

def forward_face_y1 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareState
  ≔ (r0 ≔ q0 .r1, r1 ≔ q1 .r1, r2 ≔ q2 .r1, z0 ≔ q0 .z1, z1 ≔ q1 .z1)

def forward_face_x0 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareState
  ≔ forward_face_y0 (forward_swap_square q0) (forward_swap_square q1)
      (rel forward_swap_square q2)

def forward_face_x1 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareState
  ≔ forward_face_y1 (forward_swap_square q0) (forward_swap_square q1)
      (rel forward_swap_square q2)

def forward_side_y0 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareType (forward_face_y0 q0 q1 q2)
  ≔ q2 .z0

def forward_side_y1 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareType (forward_face_y1 q0 q1 q2)
  ≔ q2 .z1

def forward_side_x0 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareType (forward_face_x0 q0 q1 q2)
  ≔ q2 .r2 .z0

def forward_side_x1 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareType (forward_face_x1 q0 q1 q2)
  ≔ q2 .r2 .z1

def forward_cross_y0 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareState
  ≔ forward_swap_square (forward_face_y0 q0 q1 q2)

def forward_cross_y1 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareState
  ≔ forward_swap_square (forward_face_y1 q0 q1 q2)

def forward_cross_x0 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareState
  ≔ forward_swap_square (forward_face_x0 q0 q1 q2)

def forward_cross_x1 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareState
  ≔ forward_swap_square (forward_face_x1 q0 q1 q2)

def forward_cross_side_y0 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareType (forward_cross_y0 q0 q1 q2)
  ≔ sym (forward_side_y0 q0 q1 q2)

def forward_cross_side_y1 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareType (forward_cross_y1 q0 q1 q2)
  ≔ sym (forward_side_y1 q0 q1 q2)

def forward_cross_side_x0 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareType (forward_cross_x0 q0 q1 q2)
  ≔ sym (forward_side_x0 q0 q1 q2)

def forward_cross_side_x1 (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : ForwardSquareType (forward_cross_x1 q0 q1 q2)
  ≔ sym (forward_side_x1 q0 q1 q2)

{` Specs do not depend on the fibre endpoints, so we can compute the
third-direction specification without the missing square fillers. `}
def ForwardSpecState : Type ≔ sig (
  s0 : ForwardState,
  s1 : ForwardState,
  s2 : Br ForwardState s0 s1 )

def forward_forget_boundary (r : ForwardBoundary) : ForwardSpecState ≔ (
  s0 ≔ r .s0,
  s1 ≔ r .s1,
  s2 ≔ r .s2)

def forward_right_at (p : ForwardSpecState) : SectionSpec
  ≔ bridge_right_spec (p .s0) (p .s1) (p .s2)

def forward_left_at (p : ForwardSpecState) : SectionSpec
  ≔ bridge_left_spec (p .s0) (p .s1) (p .s2)

def forward_cross_params (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : Br (Br ForwardSpecState)
      (rel forward_forget_boundary ((forward_cross_y0 q0 q1 q2) .r2))
      (rel forward_forget_boundary ((forward_cross_y1 q0 q1 q2) .r2))
      (rel forward_forget_boundary ((forward_cross_x0 q0 q1 q2) .r2))
      (rel forward_forget_boundary ((forward_cross_x1 q0 q1 q2) .r2))
  ≔ (s0 ≔ sym (q0 .r2 .s2), s1 ≔ sym (q1 .r2 .s2), s2 ≔ (q2 .r2 .s2)⁽³²¹⁾)

def forward_right_edge (q : ForwardSquareState) (w : ForwardSquareType q)
  : Br CompatibleSection
      (rel forward_right_at (rel forward_forget_boundary (q .r2)))
      (forward_observations (q .r0) (q .z0) .right)
      (forward_observations (q .r1) (q .z1) .right)
  ≔ (rel forward_observations (q .r2) w) .right

def forward_left_edge (q : ForwardSquareState) (w : ForwardSquareType q)
  : Br CompatibleSection
      (rel forward_left_at (rel forward_forget_boundary (q .r2)))
      (forward_observations (q .r0) (q .z0) .left)
      (forward_observations (q .r1) (q .z1) .left)
  ≔ (rel forward_observations (q .r2) w) .left

def forward_cross_right_fill (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : CompatibleSection⁽ᵖᵖ⁾
      (forward_right_at⁽ᵖᵖ⁾ (forward_cross_params q0 q1 q2))
      (forward_right_edge (forward_cross_y0 q0 q1 q2)
         (forward_cross_side_y0 q0 q1 q2))
      (forward_right_edge (forward_cross_y1 q0 q1 q2)
         (forward_cross_side_y1 q0 q1 q2))
      (forward_right_edge (forward_cross_x0 q0 q1 q2)
         (forward_cross_side_x0 q0 q1 q2))
      (forward_right_edge (forward_cross_x1 q0 q1 q2)
         (forward_cross_side_x1 q0 q1 q2))
  ≔
  let u ≔ forward_cross_y0 q0 q1 q2 in
  let v ≔ forward_cross_y1 q0 q1 q2 in
  let w ≔ forward_cross_x0 q0 q1 q2 in
  let t ≔ forward_cross_x1 q0 q1 q2 in
  square_compatible_section (forward_right (u .r0)) (forward_right (u .r1))
    (forward_right (v .r0)) (forward_right (v .r1))
    (rel forward_right (u .r2)) (rel forward_right (v .r2))
    (rel forward_right (w .r2)) (rel forward_right (t .r2))
    (forward_right_at⁽ᵖᵖ⁾ (forward_cross_params q0 q1 q2))
    (forward_observations (u .r0) (u .z0) .right)
    (forward_observations (u .r1) (u .z1) .right)
    (forward_observations (v .r0) (v .z0) .right)
    (forward_observations (v .r1) (v .z1) .right)
    (forward_right_edge u (forward_cross_side_y0 q0 q1 q2))
    (forward_right_edge v (forward_cross_side_y1 q0 q1 q2))
    (forward_right_edge w (forward_cross_side_x0 q0 q1 q2))
    (forward_right_edge t (forward_cross_side_x1 q0 q1 q2)) .centre

def forward_cross_left_fill (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  : CompatibleSection⁽ᵖᵖ⁾
      (forward_left_at⁽ᵖᵖ⁾ (forward_cross_params q0 q1 q2))
      (forward_left_edge (forward_cross_y0 q0 q1 q2)
         (forward_cross_side_y0 q0 q1 q2))
      (forward_left_edge (forward_cross_y1 q0 q1 q2)
         (forward_cross_side_y1 q0 q1 q2))
      (forward_left_edge (forward_cross_x0 q0 q1 q2)
         (forward_cross_side_x0 q0 q1 q2))
      (forward_left_edge (forward_cross_x1 q0 q1 q2)
         (forward_cross_side_x1 q0 q1 q2))
  ≔
  let u ≔ forward_cross_y0 q0 q1 q2 in
  let v ≔ forward_cross_y1 q0 q1 q2 in
  let w ≔ forward_cross_x0 q0 q1 q2 in
  let t ≔ forward_cross_x1 q0 q1 q2 in
  square_compatible_section (forward_left (u .r0)) (forward_left (u .r1))
    (forward_left (v .r0)) (forward_left (v .r1))
    (rel forward_left (u .r2)) (rel forward_left (v .r2))
    (rel forward_left (w .r2)) (rel forward_left (t .r2))
    (forward_left_at⁽ᵖᵖ⁾ (forward_cross_params q0 q1 q2))
    (forward_observations (u .r0) (u .z0) .left)
    (forward_observations (u .r1) (u .z1) .left)
    (forward_observations (v .r0) (v .z0) .left)
    (forward_observations (v .r1) (v .z1) .left)
    (forward_left_edge u (forward_cross_side_y0 q0 q1 q2))
    (forward_left_edge v (forward_cross_side_y1 q0 q1 q2))
    (forward_left_edge w (forward_cross_side_x0 q0 q1 q2))
    (forward_left_edge t (forward_cross_side_x1 q0 q1 q2)) .centre

def ForwardSpecInput (p : ForwardSpecState) : Type
  ≔ ForwardChildInput
      (s0 ≔ p .s0,
       s1 ≔ p .s1,
       s2 ≔ p .s2,
       z0 ≔ (
         forward_transfer (p .s0 .A) (p .s0 .B) (p .s0 .e) (p .s0 .Af),
         forward_comparison (p .s0 .A) (p .s0 .B) (p .s0 .e) (p .s0 .Af)),
       z1 ≔ (
         forward_transfer (p .s1 .A) (p .s1 .B) (p .s1 .e) (p .s1 .Af),
         forward_comparison (p .s1 .A) (p .s1 .B) (p .s1 .e) (p .s1 .Af)))

def forward_spec_child (p : ForwardSpecState) (b : ForwardSpecInput p)
  : ForwardState
  ≔ forward_child_state (p .s0) (p .s1) (p .s2) (b .fst) (b .snd)

def forward_child_side_state (q : ForwardSquareState)
  (b0 : ForwardChildInput (q .r0)) (b1 : ForwardChildInput (q .r1))
  (b2 : Br ForwardChildInput (q .r2) b0 b1)
  : ForwardBoundary
  ≔ (
  s0 ≔ forward_child (q .r0) b0,
  s1 ≔ forward_child (q .r1) b1,
  s2 ≔ rel forward_child (q .r2) b2,
  z0 ≔ forward_observations (q .r0) (q .z0) .children b0,
  z1 ≔ forward_observations (q .r1) (q .z1) .children b1)

def forward_child_side_fill (q : ForwardSquareState)
  (w : ForwardSquareType q) (b0 : ForwardChildInput (q .r0))
  (b1 : ForwardChildInput (q .r1))
  (b2 : Br ForwardChildInput (q .r2) b0 b1)
  : ForwardBoundaryFibre (forward_child_side_state q b0 b1 b2)
  ≔ (rel forward_observations (q .r2) w) .children b2

{` All child parameters are taken from the same selected cube of inputs. `}
def forward_cross_child (q0 q1 : ForwardSquareState)
  (q2 : Br ForwardSquareState q0 q1)
  (b00 : ForwardChildInput ((forward_cross_y0 q0 q1 q2) .r0))
  (b01 : ForwardChildInput ((forward_cross_y0 q0 q1 q2) .r1))
  (b10 : ForwardChildInput ((forward_cross_y1 q0 q1 q2) .r0))
  (b11 : ForwardChildInput ((forward_cross_y1 q0 q1 q2) .r1))
  (b02 : Br ForwardChildInput ((forward_cross_y0 q0 q1 q2) .r2) b00 b01)
  (b12 : Br ForwardChildInput ((forward_cross_y1 q0 q1 q2) .r2) b10 b11)
  (b20 : Br ForwardChildInput ((forward_cross_x0 q0 q1 q2) .r2) b00 b10)
  (b21 : Br ForwardChildInput ((forward_cross_x1 q0 q1 q2) .r2) b01 b11)
  (b22 : ForwardSpecInput⁽ᵖᵖ⁾ (forward_cross_params q0 q1 q2) b02 b12 b20
           b21)
  : ForwardSquareState
  ≔
  let u ≔ forward_cross_y0 q0 q1 q2 in
  let v ≔ forward_cross_y1 q0 q1 q2 in
  let w ≔ forward_cross_x0 q0 q1 q2 in
  let t ≔ forward_cross_x1 q0 q1 q2 in
  (r0 ≔ forward_child_side_state u b00 b01 b02,
   r1 ≔ forward_child_side_state v b10 b11 b12,
   r2 ≔ (
     s0 ≔ rel forward_child (w .r2) b20,
     s1 ≔ rel forward_child (t .r2) b21,
     s2 ≔ sym (forward_spec_child⁽ᵖᵖ⁾ (forward_cross_params q0 q1 q2) b22),
     z0 ≔
       forward_child_side_fill w (forward_cross_side_x0 q0 q1 q2) b00 b10
         b20,
     z1 ≔
       forward_child_side_fill t (forward_cross_side_x1 q0 q1 q2) b01 b11
         b21),
   z0 ≔
     forward_child_side_fill u (forward_cross_side_y0 q0 q1 q2) b00 b01 b02,
   z1 ≔
     forward_child_side_fill v (forward_cross_side_y1 q0 q1 q2) b10 b11 b12)
