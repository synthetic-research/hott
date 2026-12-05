import "outer_fragment"
import "bridge_iso"
import "transfer"
import "fibre_step"
import "uniform_local"
import "generic_local"
import "direction_fill"

def SquareFst (q : SquareState) : Type ≔ Br ((r : RelativeState) ↦ Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst)) (q .r2) (q .z0 .fst) (q .z1 .fst)

def fillSquareFst (q : SquareState) : SquareFst q ≔ [
| .trr.1 ↦ b ⤇ (firstStep q .lr .obs b.2) .fst
| .trl.1 ↦ b ⤇ (firstStep q .ll .obs b.2) .fst
| .liftr.1 ↦ b ⤇ (firstStep q .lr .obs b.2) .snd
| .liftl.1 ↦ b ⤇ (firstStep q .ll .obs b.2) .snd
| .id.1 ↦ b c ⤇ (firstStep q .li {(b.0,c.0)} {(b.1,c.1)} (b.2,c.2)) .fst
| .trr.2 ↦ b ⤇ (secondStep q .lr .obs b.2) .fst
| .trl.2 ↦ b ⤇ (secondStep q .ll .obs b.2) .fst
| .liftr.2 ↦ b ⤇ (secondStep q .lr .obs b.2) .snd
| .liftl.2 ↦ b ⤇ (secondStep q .ll .obs b.2) .snd
| .id.2 ↦ b c ⤇ (secondStep q .li {(b.0,c.0)} {(b.1,c.1)} (b.2,c.2)) .fst
| .trr.p ⤇ b ⤇ sym ((crossRightFill q.0 q.1 q.2 .obs (sym b.22)) .fst)
| .trl.p ⤇ b ⤇ sym ((crossLeftFill q.0 q.1 q.2 .obs (sym b.22)) .fst)
| .liftr.p ⤇ b ⤇ sym ((crossRightFill q.0 q.1 q.2 .obs (sym b.22)) .snd)
| .liftl.p ⤇ b ⤇ sym ((crossLeftFill q.0 q.1 q.2 .obs (sym b.22)) .snd)
| .id.p ⤇ b c ⤇ fillSquareFst (crossChild q.0 q.1 q.2
    (b.00,c.00) (b.10,c.10) (b.01,c.01) (b.11,c.11)
    (b.20,c.20) (b.21,c.21) (b.02,c.02) (b.12,c.12)
    (sym b.22,sym c.22))
]

def SndFamily (r : RelativeState) (v : Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst)) : Type ≔
  Br FibIso (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af) v (r .z0 .snd) (r .z1 .snd)

def SquareSnd (q : SquareState) (v : SquareFst q) : Type ≔
  rel SndFamily (q .r2) v (q .z0 .snd) (q .z1 .snd)

def fillSquareSnd (q : SquareState) : SquareSnd q (fillSquareFst q) ≔ [
| .trr.1 ↦ a ⤇ (firstStep q .lr .wit a.2) .fst
| .trl.1 ↦ a ⤇ (firstStep q .ll .wit a.2) .fst
| .liftr.1 ↦ a ⤇ (firstStep q .lr .wit a.2) .snd
| .liftl.1 ↦ a ⤇ (firstStep q .ll .wit a.2) .snd
| .id.1 ↦ b c ⤇ (firstStep q .li {(b.0,c.0)} {(b.1,c.1)} (b.2,c.2)) .snd
| .trr.2 ↦ a ⤇ (secondStep q .lr .wit a.2) .fst
| .trl.2 ↦ a ⤇ (secondStep q .ll .wit a.2) .fst
| .liftr.2 ↦ a ⤇ (secondStep q .lr .wit a.2) .snd
| .liftl.2 ↦ a ⤇ (secondStep q .ll .wit a.2) .snd
| .id.2 ↦ b c ⤇ (secondStep q .li {(b.0,c.0)} {(b.1,c.1)} (b.2,c.2)) .snd
| .trr.p ⤇ a ⤇ sym ((crossRightFill q.0 q.1 q.2 .wit (sym a.22)) .fst)
| .trl.p ⤇ a ⤇ sym ((crossLeftFill q.0 q.1 q.2 .wit (sym a.22)) .fst)
| .liftr.p ⤇ a ⤇ sym ((crossRightFill q.0 q.1 q.2 .wit (sym a.22)) .snd)
| .liftl.p ⤇ a ⤇ sym ((crossLeftFill q.0 q.1 q.2 .wit (sym a.22)) .snd)
| .id.p ⤇ b c ⤇ fillSquareSnd (crossChild q.0 q.1 q.2
    (b.00,c.00) (b.10,c.10) (b.01,c.01) (b.11,c.11)
    (b.20,c.20) (b.21,c.21) (b.02,c.02) (b.12,c.12)
    (sym b.22,sym c.22))
]

def fillSquare (q : SquareState) : squareType q ≔ (fillSquareFst q,fillSquareSnd q)

{` Independent conversion controls: the complete filled square retains
   both directional observation packages, not only the first. `}
def firstDirectionLaw (q : SquareState)
  : eq (Br Step (q .r2) (encodeStep (q .r0) (q .z0)) (encodeStep (q .r1) (q .z1)))
       (rel encodeStep (q .r2) (fillSquare q)) (firstStep q) ≔ rfl.

def secondDirectionLaw (q : SquareState)
  : eq (Br Step ((swapSquare q) .r2)
       (encodeStep ((swapSquare q) .r0) ((swapSquare q) .z0))
       (encodeStep ((swapSquare q) .r1) ((swapSquare q) .z1)))
       (rel encodeStep ((swapSquare q) .r2) (squareSwap q (fillSquare q)))
       (secondStep q) ≔ rfl.
