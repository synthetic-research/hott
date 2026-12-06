import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/forward"
import "../boundary/hereditary_inhabitance"
import "../boundary/compatible_sections"
import "forward_direction_fill"

def SquareFst (q : SquareState) : Type
  ≔ Br
      ((r : RelativeState) ↦
       Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst)) (q .r2)
      (q .z0 .fst) (q .z1 .fst)

def fill_square_fst (q : SquareState) : SquareFst q ≔ [
| .trr.1 ↦ b ⤇ (first_step q .lr .obs b.2) .fst
| .trl.1 ↦ b ⤇ (first_step q .ll .obs b.2) .fst
| .liftr.1 ↦ b ⤇ (first_step q .lr .obs b.2) .snd
| .liftl.1 ↦ b ⤇ (first_step q .ll .obs b.2) .snd
| .id.1 ↦ b c ⤇
    (first_step q .li {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)) .fst
| .trr.2 ↦ b ⤇ (second_step q .lr .obs b.2) .fst
| .trl.2 ↦ b ⤇ (second_step q .ll .obs b.2) .fst
| .liftr.2 ↦ b ⤇ (second_step q .lr .obs b.2) .snd
| .liftl.2 ↦ b ⤇ (second_step q .ll .obs b.2) .snd
| .id.2 ↦ b c ⤇
    (second_step q .li {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)) .fst
| .trr.p ⤇ b ⤇ sym ((cross_right_fill q.0 q.1 q.2 .obs (sym b.22)) .fst)
| .trl.p ⤇ b ⤇ sym ((cross_left_fill q.0 q.1 q.2 .obs (sym b.22)) .fst)
| .liftr.p ⤇ b ⤇ sym ((cross_right_fill q.0 q.1 q.2 .obs (sym b.22)) .snd)
| .liftl.p ⤇ b ⤇ sym ((cross_left_fill q.0 q.1 q.2 .obs (sym b.22)) .snd)
| .id.p ⤇ b c ⤇
    fill_square_fst
      (cross_child q.0 q.1 q.2 (b.00, c.00) (b.10, c.10) (b.01, c.01)
         (b.11, c.11) (b.20, c.20) (b.21, c.21) (b.02, c.02) (b.12, c.12)
         (sym b.22, sym c.22))]

def SndFamily (r : RelativeState)
  (v : Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst))
  : Type
  ≔ Br FibIso (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af) v (r .z0 .snd)
      (r .z1 .snd)

def SquareSnd (q : SquareState) (v : SquareFst q) : Type
  ≔ rel SndFamily (q .r2) v (q .z0 .snd) (q .z1 .snd)

def fill_square_snd (q : SquareState) : SquareSnd q (fill_square_fst q) ≔ [
| .trr.1 ↦ a ⤇ (first_step q .lr .wit a.2) .fst
| .trl.1 ↦ a ⤇ (first_step q .ll .wit a.2) .fst
| .liftr.1 ↦ a ⤇ (first_step q .lr .wit a.2) .snd
| .liftl.1 ↦ a ⤇ (first_step q .ll .wit a.2) .snd
| .id.1 ↦ b c ⤇
    (first_step q .li {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)) .snd
| .trr.2 ↦ a ⤇ (second_step q .lr .wit a.2) .fst
| .trl.2 ↦ a ⤇ (second_step q .ll .wit a.2) .fst
| .liftr.2 ↦ a ⤇ (second_step q .lr .wit a.2) .snd
| .liftl.2 ↦ a ⤇ (second_step q .ll .wit a.2) .snd
| .id.2 ↦ b c ⤇
    (second_step q .li {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)) .snd
| .trr.p ⤇ a ⤇ sym ((cross_right_fill q.0 q.1 q.2 .wit (sym a.22)) .fst)
| .trl.p ⤇ a ⤇ sym ((cross_left_fill q.0 q.1 q.2 .wit (sym a.22)) .fst)
| .liftr.p ⤇ a ⤇ sym ((cross_right_fill q.0 q.1 q.2 .wit (sym a.22)) .snd)
| .liftl.p ⤇ a ⤇ sym ((cross_left_fill q.0 q.1 q.2 .wit (sym a.22)) .snd)
| .id.p ⤇ b c ⤇
    fill_square_snd
      (cross_child q.0 q.1 q.2 (b.00, c.00) (b.10, c.10) (b.01, c.01)
         (b.11, c.11) (b.20, c.20) (b.21, c.21) (b.02, c.02) (b.12, c.12)
         (sym b.22, sym c.22))]

def fill_square (q : SquareState) : SquareType q ≔ (
  fill_square_fst q,
  fill_square_snd q)

{` Independent conversion controls: the complete filled square retains
both directional observation packages, not only the first. `}
def first_direction_law (q : SquareState)
  : eq
      (Br Step (q .r2) (encode_step (q .r0) (q .z0))
         (encode_step (q .r1) (q .z1)))
      (rel encode_step (q .r2) (fill_square q)) (first_step q)
  ≔ rfl.

def second_direction_law (q : SquareState)
  : eq
      (Br Step ((swap_square q) .r2)
         (encode_step ((swap_square q) .r0) ((swap_square q) .z0))
         (encode_step ((swap_square q) .r1) ((swap_square q) .z1)))
      (rel encode_step ((swap_square q) .r2)
         (square_swap q (fill_square q))) (second_step q)
  ≔ rfl.
