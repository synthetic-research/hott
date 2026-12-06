import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "direct_forward"
import "direct_backward"

{` This packages exactly the four ordinary fields of the desired
bisimulation on relative bridges. It does not supply its higher id field. `}
def RelativeLifts (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  : Type
  ≔ sig (
  trr : Br isFibrant A2 Af0 Af1 → Br isFibrant B2 Bf0 Bf1,
  liftr : (Af2 : Br isFibrant A2 Af0 Af1)
          → Br FibrancyComparison A2 B2 e2 Af2 (trr Af2) w0 w1,
  trl : Br isFibrant B2 Bf0 Bf1 → Br isFibrant A2 Af0 Af1,
  liftl : (Bf2 : Br isFibrant B2 Bf0 Bf1)
          → Br FibrancyComparison A2 B2 e2 (trl Bf2) Bf2 w0 w1 )

def relative_lifts (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  : RelativeLifts A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Bf0 Bf1 w0 w1
  ≔ (
  trr ≔ Af2 ↦
    direct_forward A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1,
  liftr ≔ Af2 ↦
    direct_forward_lift A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0
      w1,
  trl ≔ Bf2 ↦
    direct_backward A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Bf0 Bf1 Bf2 w0 w1,
  liftl ≔ Bf2 ↦
    direct_backward_lift A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Bf0 Bf1 Bf2 w0
      w1)
