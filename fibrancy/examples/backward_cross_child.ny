import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../foundations/bridge_equivalence"
import "../comparison/backward_transfer"
import "../comparison/backward"
import "backward_child_fill"
import "backward_direction_fill"
import "backward_square_selection"

{` Compatible choices on an input square are sufficient to build the
child square state with the original four supplied side witnesses.
This is a boundary construction, not a recursive filler. Checked in XVI. `}

def BackwardChoice (p : BackwardSpecState) : Type ≔ sig (
  a : Pair (p .s0 .A) (x ↦ p .s1 .A),
  b : Pair (p .s0 .B) (x ↦ p .s1 .B),
  p0 : eq (p .s0 .A) (p .s0 .e .fro (b .fst)) (a .fst),
  p1 : eq (p .s1 .A) (p .s1 .e .fro (b .snd)) (a .snd) )

def backward_choice_child (p : BackwardSpecState) (d : BackwardChoice p)
  : BackwardState
  ≔ (
  A ≔ p .s2 .A (d .a .fst) (d .a .snd),
  B ≔ p .s2 .B (d .b .fst) (d .b .snd),
  e ≔
    bridge_equiv_at (p .s0 .A) (p .s1 .A) (p .s0 .B) (p .s1 .B) (p .s2 .A)
      (p .s2 .B) (p .s0 .e) (p .s1 .e) (p .s2 .e) (d .a .fst) (d .a .snd)
      (d .b .fst) (d .b .snd) (d .p0) (d .p1),
  Bf ≔ p .s2 .Bf .id (d .b .fst) (d .b .snd))

def backward_choice_value (r : BackwardBoundary)
  (z : BackwardBoundaryFibre r)
  (d : BackwardChoice (backward_forget_boundary r))
  : BackwardFibre (backward_choice_child (backward_forget_boundary r) d)
  ≔ backward_child_at_value r z (d .a) (d .b) (d .p0) (d .p1)

def backward_choice_side (q : BackwardSquareState)
  (d0 : BackwardChoice (backward_forget_boundary (q .r0)))
  (d1 : BackwardChoice (backward_forget_boundary (q .r1)))
  (d2 : Br BackwardChoice (rel backward_forget_boundary (q .r2)) d0 d1)
  : BackwardBoundary
  ≔ (
  s0 ≔ backward_choice_child (backward_forget_boundary (q .r0)) d0,
  s1 ≔ backward_choice_child (backward_forget_boundary (q .r1)) d1,
  s2 ≔ rel backward_choice_child (rel backward_forget_boundary (q .r2)) d2,
  z0 ≔ backward_choice_value (q .r0) (q .z0) d0,
  z1 ≔ backward_choice_value (q .r1) (q .z1) d1)

def backward_choice_side_fill (q : BackwardSquareState)
  (w : BackwardSquareType q)
  (d0 : BackwardChoice (backward_forget_boundary (q .r0)))
  (d1 : BackwardChoice (backward_forget_boundary (q .r1)))
  (d2 : Br BackwardChoice (rel backward_forget_boundary (q .r2)) d0 d1)
  : BackwardBoundaryFibre (backward_choice_side q d0 d1 d2)
  ≔ rel backward_choice_value (q .r2) w d2

{` The reoriented input square includes paths, not merely the selected
points. BackwardChoice is evaluated on the complete spec square. `}
def backward_cross_child_at (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  (d00 : BackwardChoice
           (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r0)))
  (d01 : BackwardChoice
           (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r1)))
  (d10 : BackwardChoice
           (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r0)))
  (d11 : BackwardChoice
           (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r1)))
  (d02 : Br BackwardChoice
           (rel backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r2))
           d00 d01)
  (d12 : Br BackwardChoice
           (rel backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r2))
           d10 d11)
  (d20 : Br BackwardChoice
           (rel backward_forget_boundary ((backward_cross_x0 q0 q1 q2) .r2))
           d00 d10)
  (d21 : Br BackwardChoice
           (rel backward_forget_boundary ((backward_cross_x1 q0 q1 q2) .r2))
           d01 d11)
  (d22 : BackwardChoice⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2) d02 d12 d20
           d21)
  : BackwardSquareState
  ≔
  let u ≔ backward_cross_y0 q0 q1 q2 in
  let v ≔ backward_cross_y1 q0 q1 q2 in
  let w ≔ backward_cross_x0 q0 q1 q2 in
  let t ≔ backward_cross_x1 q0 q1 q2 in
  (r0 ≔ backward_choice_side u d00 d01 d02,
   r1 ≔ backward_choice_side v d10 d11 d12,
   r2 ≔ (
     s0 ≔
       rel backward_choice_child (rel backward_forget_boundary (w .r2)) d20,
     s1 ≔
       rel backward_choice_child (rel backward_forget_boundary (t .r2)) d21,
     s2 ≔
       sym (backward_choice_child⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2) d22),
     z0 ≔
       backward_choice_side_fill w (backward_cross_side_x0 q0 q1 q2) d00
         d10 d20,
     z1 ≔
       backward_choice_side_fill t (backward_cross_side_x1 q0 q1 q2) d01
         d11 d21),
   z0 ≔
     backward_choice_side_fill u (backward_cross_side_y0 q0 q1 q2) d00 d01
       d02,
   z1 ≔
     backward_choice_side_fill v (backward_cross_side_y1 q0 q1 q2) d10 d11
       d12)

{` Required and selected choices over a single spec. Their higher actions
produce compatible input squares, not independently chosen faces. `}
def BackwardSpecAInput (p : BackwardSpecState) : Type
  ≔ Pair (p .s0 .A) (x ↦ p .s1 .A)

def BackwardSpecBInput (p : BackwardSpecState) : Type
  ≔ Pair (p .s0 .B) (x ↦ p .s1 .B)

def backward_choice_inverse (p : BackwardSpecState)
  (b : BackwardSpecBInput p)
  : BackwardSpecAInput p
  ≔ (p .s0 .e .fro (b .fst), p .s1 .e .fro (b .snd))

def backward_choice_required (p : BackwardSpecState)
  (b : BackwardSpecBInput p)
  : BackwardChoice p
  ≔ (a ≔ backward_choice_inverse p b, b ≔ b, p0 ≔ rfl., p1 ≔ rfl.)

def backward_choice_selected (p : BackwardSpecState)
  (a : BackwardSpecAInput p)
  : BackwardChoice p
  ≔ (
  a ≔ a,
  b ≔ (p .s0 .e .to (a .fst), p .s1 .e .to (a .snd)),
  p0 ≔ p .s0 .e .fro_to (a .fst),
  p1 ≔ p .s1 .e .fro_to (a .snd))

def backward_choice_required_a (p : BackwardSpecState)
  (b : BackwardSpecBInput p)
  : eq (BackwardSpecAInput p) (backward_choice_required p b .a)
      (backward_choice_inverse p b)
  ≔ rfl.

def backward_choice_selected_a (p : BackwardSpecState)
  (a : BackwardSpecAInput p)
  : eq (BackwardSpecAInput p) (backward_choice_selected p a .a) a
  ≔ rfl.
