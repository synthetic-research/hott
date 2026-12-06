import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/fibrancy_transfer"
import "../comparison/backward"
import "backward_direction_fill"
import "backward_child_fill"
import "backward_cross_selection"

{` Backward square: preserve both chosen observation packages and all four
side witnesses. The comparison corecursion carries an outer path in
its state rather than transporting a recursively produced comparison. `}

def BackwardSquareFst (q : BackwardSquareState) : Type
  ≔ Br
      ((r : BackwardBoundary) ↦
       Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst)) (q .r2)
      (q .z0 .fst) (q .z1 .fst)

def fill_backward_square_fst (q : BackwardSquareState)
  : BackwardSquareFst q
  ≔ [
| .trr.1 ↦ b ⤇ (backward_first_observations q .right .obs b.2) .fst
| .trl.1 ↦ b ⤇ (backward_first_observations q .left .obs b.2) .fst
| .liftr.1 ↦ b ⤇ (backward_first_observations q .right .obs b.2) .snd
| .liftl.1 ↦ b ⤇ (backward_first_observations q .left .obs b.2) .snd
| .id.1 ↦ b c ⤇
    backward_first_observations q
      .children
      .obs {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)
| .trr.2 ↦ b ⤇ (backward_second_observations q .right .obs b.2) .fst
| .trl.2 ↦ b ⤇ (backward_second_observations q .left .obs b.2) .fst
| .liftr.2 ↦ b ⤇ (backward_second_observations q .right .obs b.2) .snd
| .liftl.2 ↦ b ⤇ (backward_second_observations q .left .obs b.2) .snd
| .id.2 ↦ b c ⤇
    backward_second_observations q
      .children
      .obs {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)
| .trr.p ⤇ b ⤇
    sym ((backward_cross_right_fill q.0 q.1 q.2 .obs (sym b.22)) .fst)
| .trl.p ⤇ b ⤇
    sym ((backward_cross_left_fill q.0 q.1 q.2 .obs (sym b.22)) .fst)
| .liftr.p ⤇ b ⤇
    sym ((backward_cross_right_fill q.0 q.1 q.2 .obs (sym b.22)) .snd)
| .liftl.p ⤇ b ⤇
    sym ((backward_cross_left_fill q.0 q.1 q.2 .obs (sym b.22)) .snd)
| .id.p ⤇ b c ⤇
    let a : BackwardCrossA q.0 q.1 q.2 ≔ (
      a00 ≔ (b.00, c.00),
      a01 ≔ (b.10, c.10),
      a10 ≔ (b.01, c.01),
      a11 ≔ (b.11, c.11),
      a02 ≔ (b.20, c.20),
      a12 ≔ (b.21, c.21),
      a20 ≔ (b.02, c.02),
      a21 ≔ (b.12, c.12),
      a22 ≔ (sym b.22, sym c.22)) in
    fill_backward_square_fst
      (backward_cross_selection_child q.0 q.1 q.2 a
         (backward_cross_selection_selected q.0 q.1 q.2 a))]

def BackwardSndFamily (r : BackwardBoundary)
  (v : Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst))
  : Type
  ≔ Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e) v (r .s2 .Bf)
      (r .z0 .snd) (r .z1 .snd)

def BackwardSquareSnd (q : BackwardSquareState) (v : BackwardSquareFst q)
  : Type
  ≔ rel BackwardSndFamily (q .r2) v (q .z0 .snd) (q .z1 .snd)

def fill_backward_square_snd_at (q : BackwardSquareState)
  (v : BackwardSquareFst q)
  (h : eq (BackwardSquareFst q) (fill_backward_square_fst q) v)
  : BackwardSquareSnd q v
  ≔ match h [
| rfl. ↦ [
  | .trr.1 ↦ a ⤇ (backward_first_observations q .right .wit a.2) .fst
  | .trl.1 ↦ a ⤇ (backward_first_observations q .left .wit a.2) .fst
  | .liftr.1 ↦ a ⤇ (backward_first_observations q .right .wit a.2) .snd
  | .liftl.1 ↦ a ⤇ (backward_first_observations q .left .wit a.2) .snd
  | .id.1 ↦ b c ⤇
      backward_first_observations q
        .children
        .wit {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)
  | .trr.2 ↦ a ⤇ (backward_second_observations q .right .wit a.2) .fst
  | .trl.2 ↦ a ⤇ (backward_second_observations q .left .wit a.2) .fst
  | .liftr.2 ↦ a ⤇ (backward_second_observations q .right .wit a.2) .snd
  | .liftl.2 ↦ a ⤇ (backward_second_observations q .left .wit a.2) .snd
  | .id.2 ↦ b c ⤇
      backward_second_observations q
        .children
        .wit {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)
  | .trr.p ⤇ a ⤇
      sym ((backward_cross_right_fill q.0 q.1 q.2 .wit (sym a.22)) .fst)
  | .trl.p ⤇ a ⤇
      sym ((backward_cross_left_fill q.0 q.1 q.2 .wit (sym a.22)) .fst)
  | .liftr.p ⤇ a ⤇
      sym ((backward_cross_right_fill q.0 q.1 q.2 .wit (sym a.22)) .snd)
  | .liftl.p ⤇ a ⤇
      sym ((backward_cross_left_fill q.0 q.1 q.2 .wit (sym a.22)) .snd)
  | .id.p ⤇ b c ⤇
      let k : BackwardCrossB q.0 q.1 q.2 ≔ (
        b00 ≔ (b.00, c.00),
        b01 ≔ (b.10, c.10),
        b10 ≔ (b.01, c.01),
        b11 ≔ (b.11, c.11),
        b02 ≔ (b.20, c.20),
        b12 ≔ (b.21, c.21),
        b20 ≔ (b.02, c.02),
        b21 ≔ (b.12, c.12),
        b22 ≔ (sym b.22, sym c.22)) in
      let a ≔ backward_cross_inverse q.0 q.1 q.2 k in
      let U ≔ BackwardCrossSelection q.0 q.1 q.2 a in
      let u ≔ backward_cross_selection_required q.0 q.1 q.2 k in
      let w ≔ backward_cross_selection_selected q.0 q.1 q.2 a in
      let r ≔ backward_cross_selection_child q.0 q.1 q.2 a u in
      let D ≔ BackwardSquareFst r in
      let H : U → D
        ≔ g ↦
          fill_backward_square_fst
            (backward_cross_selection_child q.0 q.1 q.2 a g) in
      let p
        ≔ outer.ap U D H u w (backward_cross_selection_path q.0 q.1 q.2 k)
        in
      fill_backward_square_snd_at r (H w) p]]

def fill_backward_square_snd (q : BackwardSquareState)
  : BackwardSquareSnd q (fill_backward_square_fst q)
  ≔ fill_backward_square_snd_at q (fill_backward_square_fst q) rfl.

def fill_backward_square (q : BackwardSquareState) : BackwardSquareType q
  ≔ (fill_backward_square_fst q, fill_backward_square_snd q)

def backward_first_direction_law (q : BackwardSquareState)
  : eq
      (Br BackwardObservations (q .r2)
         (backward_observations (q .r0) (q .z0))
         (backward_observations (q .r1) (q .z1)))
      (rel backward_observations (q .r2) (fill_backward_square q))
      (backward_first_observations q)
  ≔ rfl.

def backward_second_direction_law (q : BackwardSquareState)
  : eq
      (Br BackwardObservations ((backward_swap_square q) .r2)
         (backward_observations ((backward_swap_square q) .r0)
            ((backward_swap_square q) .z0))
         (backward_observations ((backward_swap_square q) .r1)
            ((backward_swap_square q) .z1)))
      (rel backward_observations ((backward_swap_square q) .r2)
         (backward_square_swap q (fill_backward_square q)))
      (backward_second_observations q)
  ≔ rfl.
