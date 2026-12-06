import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"

{` Negative conversion control: arbitrary target boundaries cannot simply be
   replaced by the transfer-selected boundaries. This is not a no-go theorem. `}
def wrong_boundary (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (a0 : isFibrant A0) (a1 : isFibrant A1) (a2 : Br isFibrant A2 a0 a1)
  (b0 : isFibrant B0) (b1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 a0 b0) (w1 : FibrancyComparison A1 B1 e1 a1 b1)
  : Br isFibrant B2 b0 b1
  ≔ rel forward_transfer A2 B2 e2 a2
