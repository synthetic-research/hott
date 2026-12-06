import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"

def forward_transfer_with_bridge_equiv (N : BridgeEquivInterface)
  (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  : isFibrant B
  ≔ [
| .trr.p ↦ b0 ↦ e.1 .to (Af.2 .trr (e.0 .fro b0))
| .trl.p ↦ b1 ↦ e.0 .to (Af.2 .trl (e.1 .fro b1))
| .liftr.p ↦ b0 ↦
    outer.tr B.0 (b ↦ B.2 b (e.1 .to (Af.2 .trr (e.0 .fro b0))))
      (e.0 .to (e.0 .fro b0)) b0 (e.0 .to_fro b0)
      (e.2 .to (Af.2 .liftr (e.0 .fro b0)))
| .liftl.p ↦ b1 ↦
    outer.tr B.1 (b ↦ B.2 (e.0 .to (Af.2 .trl (e.1 .fro b1))) b)
      (e.1 .to (e.1 .fro b1)) b1 (e.1 .to_fro b1)
      (e.2 .to (Af.2 .liftl (e.1 .fro b1)))
| .id.p ↦ b0 b1 ↦
    forward_transfer_with_bridge_equiv N.0
      (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
      (N.0 A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
      (Af.2 .id (e.0 .fro b0) (e.1 .fro b1))]

def forward_comparison_with_bridge_equiv (N : BridgeEquivInterface)
  (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  : FibrancyComparisonWithBridgeEquiv N A B e Af
      (forward_transfer_with_bridge_equiv N A B e Af)
  ≔ [
| .trr.p ↦ a0 ↦
    outer.ap A.0 B.1 (a ↦ e.1 .to (Af.2 .trr a)) a0 (e.0 .fro (e.0 .to a0))
      (eq.inv A.0 (e.0 .fro (e.0 .to a0)) a0 (e.0 .fro_to a0))
| .liftr.p ↦ a0 ↦
    compare_lift A.0 B.0 B.1 (e.0 .to) (a ↦ e.1 .to (Af.2 .trr a))
      (b0 b1 ↦ B.2 b0 b1) (a ↦ e.2 .to (Af.2 .liftr a))
      (e.0 .fro (e.0 .to a0)) a0 (e.0 .fro_to a0)
      (e.0 .to_fro (e.0 .to a0)) (e.0 .to_fro_to a0)
| .trl.p ↦ a1 ↦
    outer.ap A.1 B.0 (a ↦ e.0 .to (Af.2 .trl a)) a1 (e.1 .fro (e.1 .to a1))
      (eq.inv A.1 (e.1 .fro (e.1 .to a1)) a1 (e.1 .fro_to a1))
| .liftl.p ↦ a1 ↦
    compare_lift A.1 B.1 B.0 (e.1 .to) (a ↦ e.0 .to (Af.2 .trl a))
      (b1 b0 ↦ B.2 b0 b1) (a ↦ e.2 .to (Af.2 .liftl a))
      (e.1 .fro (e.1 .to a1)) a1 (e.1 .fro_to a1)
      (e.1 .to_fro (e.1 .to a1)) (e.1 .to_fro_to a1)
| .id.p ↦ b0 b1 ↦
    forward_comparison_with_bridge_equiv N.0
      (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
      (N.0 A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
      (Af.2 .id (e.0 .fro b0) (e.1 .fro b1))]
