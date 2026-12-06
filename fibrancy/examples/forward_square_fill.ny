import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/forward"
import "../boundary/hereditary_inhabitance"
import "../boundary/compatible_sections"
import "forward_direction_fill"

def ForwardSquareFst (q : ForwardSquareState) : Type
  ≔ Br
      ((r : ForwardBoundary) ↦
       Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst)) (q .r2)
      (q .z0 .fst) (q .z1 .fst)

def fill_forward_square_fst (q : ForwardSquareState) : ForwardSquareFst q
  ≔ [
| .trr.1 ↦ b ⤇ (forward_first_observations q .right .obs b.2) .fst
| .trl.1 ↦ b ⤇ (forward_first_observations q .left .obs b.2) .fst
| .liftr.1 ↦ b ⤇ (forward_first_observations q .right .obs b.2) .snd
| .liftl.1 ↦ b ⤇ (forward_first_observations q .left .obs b.2) .snd
| .id.1 ↦ b c ⤇
    (forward_first_observations q
     .children {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)) .fst
| .trr.2 ↦ b ⤇ (forward_second_observations q .right .obs b.2) .fst
| .trl.2 ↦ b ⤇ (forward_second_observations q .left .obs b.2) .fst
| .liftr.2 ↦ b ⤇ (forward_second_observations q .right .obs b.2) .snd
| .liftl.2 ↦ b ⤇ (forward_second_observations q .left .obs b.2) .snd
| .id.2 ↦ b c ⤇
    (forward_second_observations q
     .children {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)) .fst
| .trr.p ⤇ b ⤇
    sym ((forward_cross_right_fill q.0 q.1 q.2 .obs (sym b.22)) .fst)
| .trl.p ⤇ b ⤇
    sym ((forward_cross_left_fill q.0 q.1 q.2 .obs (sym b.22)) .fst)
| .liftr.p ⤇ b ⤇
    sym ((forward_cross_right_fill q.0 q.1 q.2 .obs (sym b.22)) .snd)
| .liftl.p ⤇ b ⤇
    sym ((forward_cross_left_fill q.0 q.1 q.2 .obs (sym b.22)) .snd)
| .id.p ⤇ b c ⤇
    fill_forward_square_fst
      (forward_cross_child q.0 q.1 q.2 (b.00, c.00) (b.10, c.10)
         (b.01, c.01) (b.11, c.11) (b.20, c.20) (b.21, c.21) (b.02, c.02)
         (b.12, c.12) (sym b.22, sym c.22))]

def ForwardSndFamily (r : ForwardBoundary)
  (v : Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst))
  : Type
  ≔ Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af) v
      (r .z0 .snd) (r .z1 .snd)

def ForwardSquareSnd (q : ForwardSquareState) (v : ForwardSquareFst q)
  : Type
  ≔ rel ForwardSndFamily (q .r2) v (q .z0 .snd) (q .z1 .snd)

def fill_forward_square_snd (q : ForwardSquareState)
  : ForwardSquareSnd q (fill_forward_square_fst q)
  ≔ [
| .trr.1 ↦ a ⤇ (forward_first_observations q .right .wit a.2) .fst
| .trl.1 ↦ a ⤇ (forward_first_observations q .left .wit a.2) .fst
| .liftr.1 ↦ a ⤇ (forward_first_observations q .right .wit a.2) .snd
| .liftl.1 ↦ a ⤇ (forward_first_observations q .left .wit a.2) .snd
| .id.1 ↦ b c ⤇
    (forward_first_observations q
     .children {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)) .snd
| .trr.2 ↦ a ⤇ (forward_second_observations q .right .wit a.2) .fst
| .trl.2 ↦ a ⤇ (forward_second_observations q .left .wit a.2) .fst
| .liftr.2 ↦ a ⤇ (forward_second_observations q .right .wit a.2) .snd
| .liftl.2 ↦ a ⤇ (forward_second_observations q .left .wit a.2) .snd
| .id.2 ↦ b c ⤇
    (forward_second_observations q
     .children {(b.0, c.0)} {(b.1, c.1)} (b.2, c.2)) .snd
| .trr.p ⤇ a ⤇
    sym ((forward_cross_right_fill q.0 q.1 q.2 .wit (sym a.22)) .fst)
| .trl.p ⤇ a ⤇
    sym ((forward_cross_left_fill q.0 q.1 q.2 .wit (sym a.22)) .fst)
| .liftr.p ⤇ a ⤇
    sym ((forward_cross_right_fill q.0 q.1 q.2 .wit (sym a.22)) .snd)
| .liftl.p ⤇ a ⤇
    sym ((forward_cross_left_fill q.0 q.1 q.2 .wit (sym a.22)) .snd)
| .id.p ⤇ b c ⤇
    fill_forward_square_snd
      (forward_cross_child q.0 q.1 q.2 (b.00, c.00) (b.10, c.10)
         (b.01, c.01) (b.11, c.11) (b.20, c.20) (b.21, c.21) (b.02, c.02)
         (b.12, c.12) (sym b.22, sym c.22))]

def fill_forward_square (q : ForwardSquareState) : ForwardSquareType q ≔ (
  fill_forward_square_fst q,
  fill_forward_square_snd q)

{` Independent conversion controls: the complete filled square retains
both directional observation packages, not only the first. `}
def forward_first_direction_law (q : ForwardSquareState)
  : eq
      (Br ForwardObservations (q .r2)
         (forward_observations (q .r0) (q .z0))
         (forward_observations (q .r1) (q .z1)))
      (rel forward_observations (q .r2) (fill_forward_square q))
      (forward_first_observations q)
  ≔ rfl.

def forward_second_direction_law (q : ForwardSquareState)
  : eq
      (Br ForwardObservations ((forward_swap_square q) .r2)
         (forward_observations ((forward_swap_square q) .r0)
            ((forward_swap_square q) .z0))
         (forward_observations ((forward_swap_square q) .r1)
            ((forward_swap_square q) .z1)))
      (rel forward_observations ((forward_swap_square q) .r2)
         (forward_square_swap q (fill_forward_square q)))
      (forward_second_observations q)
  ≔ rfl.
