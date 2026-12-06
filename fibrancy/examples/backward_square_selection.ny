import "../foundations/dependent_equality"
import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../comparison/backward_specs"
import "../comparison/backward"
import "../comparison/selections"
import "backward_child_fill"

{` A compatible square of inverse-image selections, not four unrelated
edge selections. Checked with pinned Narya in checkpoint XVI. `}

def BackwardPickBoundary : Type ≔ sig (
  s0 : BackwardState,
  s1 : BackwardState,
  s2 : Br BackwardState s0 s1,
  a0 : s0 .A,
  a1 : s1 .A,
  a2 : s2 .A a0 a1 )

def BackwardPickAt (p : BackwardPickBoundary) : Type
  ≔ BackwardPick (p .s0) (p .s1) (p .s2) (p .a0) (p .a1) (p .a2)

def backward_pick_contr_at (p : BackwardPickBoundary)
  : Contr (BackwardPickAt p)
  ≔ selection_contr (p .s0 .A) (p .s1 .A) (p .s0 .B) (p .s1 .B) (p .s2 .A)
      (p .s2 .B) (p .s0 .e) (p .s1 .e) (p .s2 .e) (p .a0) (p .a1) (p .a2)

def backward_pick_at_selected (p : BackwardPickBoundary) : BackwardPickAt p
  ≔ backward_pick_selected (p .s0) (p .s1) (p .s2) (p .a0) (p .a1) (p .a2)

{` All nine cells of the input square are carried together. The last
component is a bridge in the dependent Selection family and therefore
includes the two transverse edges and the square, with shared corners. `}
def BackwardPickSquare (p0 p1 : BackwardPickBoundary)
  (p2 : Br BackwardPickBoundary p0 p1)
  : Type
  ≔ Pair (BackwardPickAt p0)
      (u ↦ Pair (BackwardPickAt p1) (v ↦ Br BackwardPickAt p2 u v))

def backward_pick_square_contr (p0 p1 : BackwardPickBoundary)
  (p2 : Br BackwardPickBoundary p0 p1)
  : Contr (BackwardPickSquare p0 p1 p2)
  ≔
  let U ≔ BackwardPickAt p0 in
  let V ≔ BackwardPickAt p1 in
  let R ≔ rel BackwardPickAt p2 in
  let c0 ≔ backward_pick_contr_at p0 in
  let c1 ≔ backward_pick_contr_at p1 in
  let c2 ≔ rel backward_pick_contr_at p2 in
  sigma_contr U (u ↦ Pair V (v ↦ R u v)) c0
    (u ↦ sigma_contr V (v ↦ R u v) c1 (v ↦ contr_bridge U V R c0 c1 c2 u v))

def backward_pick_square_path (p0 p1 : BackwardPickBoundary)
  (p2 : Br BackwardPickBoundary p0 p1) (u v : BackwardPickSquare p0 p1 p2)
  : eq (BackwardPickSquare p0 p1 p2) u v
  ≔
  let D ≔ BackwardPickSquare p0 p1 p2 in
  let c ≔ backward_pick_square_contr p0 p1 p2 in
  eq.cat D u (c .centre) v (c .contract u)
    (eq.inv D v (c .centre) (c .contract v))

def backward_pick_square_selected (p0 p1 : BackwardPickBoundary)
  (p2 : Br BackwardPickBoundary p0 p1)
  : BackwardPickSquare p0 p1 p2
  ≔ (
  backward_pick_at_selected p0,
  (backward_pick_at_selected p1, rel backward_pick_at_selected p2))

def BackwardRequiredBoundary : Type ≔ sig (
  s0 : BackwardState,
  s1 : BackwardState,
  s2 : Br BackwardState s0 s1,
  b0 : s0 .B,
  b1 : s1 .B,
  b2 : s2 .B b0 b1 )

def backward_inverse_boundary (b : BackwardRequiredBoundary)
  : BackwardPickBoundary
  ≔ (
  s0 ≔ b .s0,
  s1 ≔ b .s1,
  s2 ≔ b .s2,
  a0 ≔ b .s0 .e .fro (b .b0),
  a1 ≔ b .s1 .e .fro (b .b1),
  a2 ≔ b .s2 .e .fro (b .b2))

def backward_pick_at_required (b : BackwardRequiredBoundary)
  : BackwardPickAt (backward_inverse_boundary b)
  ≔ backward_pick_required (b .s0) (b .s1) (b .s2) (b .b0) (b .b1) (b .b2)

def BackwardRequiredSquare (b0 b1 : BackwardRequiredBoundary)
  (b2 : Br BackwardRequiredBoundary b0 b1)
  : Type
  ≔ BackwardPickSquare (backward_inverse_boundary b0)
      (backward_inverse_boundary b1) (rel backward_inverse_boundary b2)

def backward_required_square (b0 b1 : BackwardRequiredBoundary)
  (b2 : Br BackwardRequiredBoundary b0 b1)
  : BackwardRequiredSquare b0 b1 b2
  ≔ (
  backward_pick_at_required b0,
  (backward_pick_at_required b1, rel backward_pick_at_required b2))

def backward_selected_square (b0 b1 : BackwardRequiredBoundary)
  (b2 : Br BackwardRequiredBoundary b0 b1)
  : BackwardRequiredSquare b0 b1 b2
  ≔ backward_pick_square_selected (backward_inverse_boundary b0)
      (backward_inverse_boundary b1) (rel backward_inverse_boundary b2)

def backward_required_selected_path (b0 b1 : BackwardRequiredBoundary)
  (b2 : Br BackwardRequiredBoundary b0 b1)
  : eq (BackwardRequiredSquare b0 b1 b2)
      (backward_required_square b0 b1 b2)
      (backward_selected_square b0 b1 b2)
  ≔ backward_pick_square_path (backward_inverse_boundary b0)
      (backward_inverse_boundary b1) (rel backward_inverse_boundary b2)
      (backward_required_square b0 b1 b2)
      (backward_selected_square b0 b1 b2)

{` A fixed output type is essential: the observation can depend on the
selection as a value, but its type must be independent of the chosen
B-boundary. The dependent comparison may then be transported. `}
def backward_square_selection_transport (b0 b1 : BackwardRequiredBoundary)
  (b2 : Br BackwardRequiredBoundary b0 b1) (D : Type)
  (H : BackwardRequiredSquare b0 b1 b2 → D) (P : D → Type)
  (w : P (H (backward_required_square b0 b1 b2)))
  : P (H (backward_selected_square b0 b1 b2))
  ≔ outer.tr D P (H (backward_required_square b0 b1 b2))
      (H (backward_selected_square b0 b1 b2))
      (outer.ap (BackwardRequiredSquare b0 b1 b2) D H
         (backward_required_square b0 b1 b2)
         (backward_selected_square b0 b1 b2)
         (backward_required_selected_path b0 b1 b2)) w
