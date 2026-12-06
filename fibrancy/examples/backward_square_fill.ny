import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/fibrancy_transfer"
import "../comparison/backward"
import "backward_direction_fill"
import "backward_child_fill"
import "backward_cross_selection"

{` Reverse square: preserve both chosen observation packages and all four
side witnesses. The comparison corecursion carries an outer path in
its state rather than transporting a recursively produced comparison. `}

def BackSquareFst (q : BackSquareState) : Type
  ≔ Br
      ((r : BackRelativeState) ↦
       Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst)) (q .r2)
      (q .z0 .fst) (q .z1 .fst)

def fill_back_square_fst (q : BackSquareState) : BackSquareFst q ≔ [
| .trr.1 ↦ b ⤇ (back_first_step q .lr .obs b.2) .fst
| .trl.1 ↦ b ⤇ (back_first_step q .ll .obs b.2) .fst
| .liftr.1 ↦ b ⤇ (back_first_step q .lr .obs b.2) .snd
| .liftl.1 ↦ b ⤇ (back_first_step q .ll .obs b.2) .snd
| .id.1 ↦ b c ⤇
    back_first_step q .child .obs {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)
| .trr.2 ↦ b ⤇ (back_second_step q .lr .obs b.2) .fst
| .trl.2 ↦ b ⤇ (back_second_step q .ll .obs b.2) .fst
| .liftr.2 ↦ b ⤇ (back_second_step q .lr .obs b.2) .snd
| .liftl.2 ↦ b ⤇ (back_second_step q .ll .obs b.2) .snd
| .id.2 ↦ b c ⤇
    back_second_step q .child .obs {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)
| .trr.p ⤇ b ⤇
    sym ((back_cross_right_fill q.0 q.1 q.2 .obs (sym b.22)) .fst)
| .trl.p ⤇ b ⤇
    sym ((back_cross_left_fill q.0 q.1 q.2 .obs (sym b.22)) .fst)
| .liftr.p ⤇ b ⤇
    sym ((back_cross_right_fill q.0 q.1 q.2 .obs (sym b.22)) .snd)
| .liftl.p ⤇ b ⤇
    sym ((back_cross_left_fill q.0 q.1 q.2 .obs (sym b.22)) .snd)
| .id.p ⤇ b c ⤇
    let a : BackCrossA q.0 q.1 q.2 ≔ (
      a00 ≔ (b.00, c.00),
      a01 ≔ (b.10, c.10),
      a10 ≔ (b.01, c.01),
      a11 ≔ (b.11, c.11),
      a02 ≔ (b.20, c.20),
      a12 ≔ (b.21, c.21),
      a20 ≔ (b.02, c.02),
      a21 ≔ (b.12, c.12),
      a22 ≔ (sym b.22, sym c.22)) in
    fill_back_square_fst
      (back_cross_selection_child q.0 q.1 q.2 a
         (back_cross_selection_selected q.0 q.1 q.2 a))]

def BackSndFamily (r : BackRelativeState)
  (v : Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst))
  : Type
  ≔ Br FibIso (r .s2 .A) (r .s2 .B) (r .s2 .e) v (r .s2 .Bf) (r .z0 .snd)
      (r .z1 .snd)

def BackSquareSnd (q : BackSquareState) (v : BackSquareFst q) : Type
  ≔ rel BackSndFamily (q .r2) v (q .z0 .snd) (q .z1 .snd)

def fill_back_square_snd_at (q : BackSquareState) (v : BackSquareFst q)
  (h : eq (BackSquareFst q) (fill_back_square_fst q) v)
  : BackSquareSnd q v
  ≔ match h [
| rfl. ↦ [
  | .trr.1 ↦ a ⤇ (back_first_step q .lr .wit a.2) .fst
  | .trl.1 ↦ a ⤇ (back_first_step q .ll .wit a.2) .fst
  | .liftr.1 ↦ a ⤇ (back_first_step q .lr .wit a.2) .snd
  | .liftl.1 ↦ a ⤇ (back_first_step q .ll .wit a.2) .snd
  | .id.1 ↦ b c ⤇
      back_first_step q .child .wit {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)
  | .trr.2 ↦ a ⤇ (back_second_step q .lr .wit a.2) .fst
  | .trl.2 ↦ a ⤇ (back_second_step q .ll .wit a.2) .fst
  | .liftr.2 ↦ a ⤇ (back_second_step q .lr .wit a.2) .snd
  | .liftl.2 ↦ a ⤇ (back_second_step q .ll .wit a.2) .snd
  | .id.2 ↦ b c ⤇
      back_second_step q .child .wit {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)
  | .trr.p ⤇ a ⤇
      sym ((back_cross_right_fill q.0 q.1 q.2 .wit (sym a.22)) .fst)
  | .trl.p ⤇ a ⤇
      sym ((back_cross_left_fill q.0 q.1 q.2 .wit (sym a.22)) .fst)
  | .liftr.p ⤇ a ⤇
      sym ((back_cross_right_fill q.0 q.1 q.2 .wit (sym a.22)) .snd)
  | .liftl.p ⤇ a ⤇
      sym ((back_cross_left_fill q.0 q.1 q.2 .wit (sym a.22)) .snd)
  | .id.p ⤇ b c ⤇
      let k : BackCrossB q.0 q.1 q.2 ≔ (
        b00 ≔ (b.00, c.00),
        b01 ≔ (b.10, c.10),
        b10 ≔ (b.01, c.01),
        b11 ≔ (b.11, c.11),
        b02 ≔ (b.20, c.20),
        b12 ≔ (b.21, c.21),
        b20 ≔ (b.02, c.02),
        b21 ≔ (b.12, c.12),
        b22 ≔ (sym b.22, sym c.22)) in
      let a ≔ back_cross_inverse q.0 q.1 q.2 k in
      let U ≔ BackCrossSelection q.0 q.1 q.2 a in
      let u ≔ back_cross_selection_required q.0 q.1 q.2 k in
      let w ≔ back_cross_selection_selected q.0 q.1 q.2 a in
      let r ≔ back_cross_selection_child q.0 q.1 q.2 a u in
      let D ≔ BackSquareFst r in
      let H : U → D
        ≔ g ↦
          fill_back_square_fst (back_cross_selection_child q.0 q.1 q.2 a g)
        in
      let p
        ≔ outer.ap U D H u w (back_cross_selection_path q.0 q.1 q.2 k) in
      fill_back_square_snd_at r (H w) p]]

def fill_back_square_snd (q : BackSquareState)
  : BackSquareSnd q (fill_back_square_fst q)
  ≔ fill_back_square_snd_at q (fill_back_square_fst q) rfl.

def fill_back_square (q : BackSquareState) : BackSquareType q ≔ (
  fill_back_square_fst q,
  fill_back_square_snd q)

def back_first_direction_law (q : BackSquareState)
  : eq
      (Br BackStep (q .r2) (encode_back (q .r0) (q .z0))
         (encode_back (q .r1) (q .z1)))
      (rel encode_back (q .r2) (fill_back_square q)) (back_first_step q)
  ≔ rfl.

def back_second_direction_law (q : BackSquareState)
  : eq
      (Br BackStep ((back_swap_square q) .r2)
         (encode_back ((back_swap_square q) .r0) ((back_swap_square q) .z0))
         (encode_back ((back_swap_square q) .r1) ((back_swap_square q) .z1)))
      (rel encode_back ((back_swap_square q) .r2)
         (back_square_swap q (fill_back_square q))) (back_second_step q)
  ≔ rfl.
