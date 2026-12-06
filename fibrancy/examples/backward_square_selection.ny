import "../foundations/dependent_equality"
import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../comparison/backward_specs"
import "../comparison/backward"
import "../comparison/selections"
import "backward_child_fill"

{` A compatible square of inverse-image selections, not four unrelated
edge selections. Checked with pinned Narya in checkpoint XVI. `}

def BackPickBoundary : Type ≔ sig (
  s0 : BackState,
  s1 : BackState,
  s2 : Br BackState s0 s1,
  a0 : s0 .A,
  a1 : s1 .A,
  a2 : s2 .A a0 a1 )

def BackPickAt (p : BackPickBoundary) : Type
  ≔ BackPick (p .s0) (p .s1) (p .s2) (p .a0) (p .a1) (p .a2)

def back_pick_contr_at (p : BackPickBoundary) : Contr (BackPickAt p)
  ≔ selection_contr (p .s0 .A) (p .s1 .A) (p .s0 .B) (p .s1 .B) (p .s2 .A)
      (p .s2 .B) (p .s0 .e) (p .s1 .e) (p .s2 .e) (p .a0) (p .a1) (p .a2)

def back_pick_at_selected (p : BackPickBoundary) : BackPickAt p
  ≔ back_pick_selected (p .s0) (p .s1) (p .s2) (p .a0) (p .a1) (p .a2)

{` All nine cells of the input square are carried together. The last
component is a bridge in the dependent Selection family and therefore
includes the two transverse edges and the square, with shared corners. `}
def BackPickSquare (p0 p1 : BackPickBoundary)
  (p2 : Br BackPickBoundary p0 p1)
  : Type
  ≔ Pair (BackPickAt p0)
      (u ↦ Pair (BackPickAt p1) (v ↦ Br BackPickAt p2 u v))

def back_pick_square_contr (p0 p1 : BackPickBoundary)
  (p2 : Br BackPickBoundary p0 p1)
  : Contr (BackPickSquare p0 p1 p2)
  ≔
  let U ≔ BackPickAt p0 in
  let V ≔ BackPickAt p1 in
  let R ≔ rel BackPickAt p2 in
  let c0 ≔ back_pick_contr_at p0 in
  let c1 ≔ back_pick_contr_at p1 in
  let c2 ≔ rel back_pick_contr_at p2 in
  sigma_contr U (u ↦ Pair V (v ↦ R u v)) c0
    (u ↦ sigma_contr V (v ↦ R u v) c1 (v ↦ contr_bridge U V R c0 c1 c2 u v))

def back_pick_square_path (p0 p1 : BackPickBoundary)
  (p2 : Br BackPickBoundary p0 p1) (u v : BackPickSquare p0 p1 p2)
  : eq (BackPickSquare p0 p1 p2) u v
  ≔
  let D ≔ BackPickSquare p0 p1 p2 in
  let c ≔ back_pick_square_contr p0 p1 p2 in
  eq.cat D u (c .centre) v (c .contract u)
    (eq.inv D v (c .centre) (c .contract v))

def back_pick_square_selected (p0 p1 : BackPickBoundary)
  (p2 : Br BackPickBoundary p0 p1)
  : BackPickSquare p0 p1 p2
  ≔ (
  back_pick_at_selected p0,
  (back_pick_at_selected p1, rel back_pick_at_selected p2))

def BackRequiredBoundary : Type ≔ sig (
  s0 : BackState,
  s1 : BackState,
  s2 : Br BackState s0 s1,
  b0 : s0 .B,
  b1 : s1 .B,
  b2 : s2 .B b0 b1 )

def back_inverse_boundary (b : BackRequiredBoundary) : BackPickBoundary ≔ (
  s0 ≔ b .s0,
  s1 ≔ b .s1,
  s2 ≔ b .s2,
  a0 ≔ b .s0 .e .fro (b .b0),
  a1 ≔ b .s1 .e .fro (b .b1),
  a2 ≔ b .s2 .e .fro (b .b2))

def back_pick_at_required (b : BackRequiredBoundary)
  : BackPickAt (back_inverse_boundary b)
  ≔ back_pick_required (b .s0) (b .s1) (b .s2) (b .b0) (b .b1) (b .b2)

def BackRequiredSquare (b0 b1 : BackRequiredBoundary)
  (b2 : Br BackRequiredBoundary b0 b1)
  : Type
  ≔ BackPickSquare (back_inverse_boundary b0) (back_inverse_boundary b1)
      (rel back_inverse_boundary b2)

def back_required_square (b0 b1 : BackRequiredBoundary)
  (b2 : Br BackRequiredBoundary b0 b1)
  : BackRequiredSquare b0 b1 b2
  ≔ (
  back_pick_at_required b0,
  (back_pick_at_required b1, rel back_pick_at_required b2))

def back_selected_square (b0 b1 : BackRequiredBoundary)
  (b2 : Br BackRequiredBoundary b0 b1)
  : BackRequiredSquare b0 b1 b2
  ≔ back_pick_square_selected (back_inverse_boundary b0)
      (back_inverse_boundary b1) (rel back_inverse_boundary b2)

def back_required_selected_path (b0 b1 : BackRequiredBoundary)
  (b2 : Br BackRequiredBoundary b0 b1)
  : eq (BackRequiredSquare b0 b1 b2) (back_required_square b0 b1 b2)
      (back_selected_square b0 b1 b2)
  ≔ back_pick_square_path (back_inverse_boundary b0)
      (back_inverse_boundary b1) (rel back_inverse_boundary b2)
      (back_required_square b0 b1 b2) (back_selected_square b0 b1 b2)

{` A fixed output type is essential: the observation can depend on the
selection as a value, but its type must be independent of the chosen
B-boundary. The dependent comparison may then be transported. `}
def back_square_selection_transport (b0 b1 : BackRequiredBoundary)
  (b2 : Br BackRequiredBoundary b0 b1) (D : Type)
  (H : BackRequiredSquare b0 b1 b2 → D) (P : D → Type)
  (w : P (H (back_required_square b0 b1 b2)))
  : P (H (back_selected_square b0 b1 b2))
  ≔ outer.tr D P (H (back_required_square b0 b1 b2))
      (H (back_selected_square b0 b1 b2))
      (outer.ap (BackRequiredSquare b0 b1 b2) D H
         (back_required_square b0 b1 b2) (back_selected_square b0 b1 b2)
         (back_required_selected_path b0 b1 b2)) w
