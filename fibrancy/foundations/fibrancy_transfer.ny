import "outer_fragment"
import "dependent_equality"
import "bridge_equivalence"

def isFibrant (A : Type) : Type ≔ codata [
| x .trr.p : A.0 → A.1
| x .trl.p : A.1 → A.0
| x .liftr.p : (a0 : A.0) → A.2 a0 (x.2 .trr a0)
| x .liftl.p : (a1 : A.1) → A.2 (x.2 .trl a1) a1
| x .id.p : (a0 : A.0) (a1 : A.1) → isFibrant (A.2 a0 a1) ]

{` The explicit parameter is the exact signature of upstream Id_eqv. `}
def BridgeEquivInterface : Type
  ≔ (A0 A1 : Type) (A2 : Br Type A0 A1) (B0 B1 : Type) (B2 : Br Type B0 B1)
    (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1) (b0 : B0)
    (b1 : B1)
    → Eqv (A2 (e0 .fro b0) (e1 .fro b1)) (B2 b0 b1)

def bridge_equiv_interface : BridgeEquivInterface ≔ bridge_equiv

def forward_transfer (A B : Type) (e : Eqv A B) (Af : isFibrant A)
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
    forward_transfer (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
      (bridge_equiv A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
      (Af.2 .id (e.0 .fro b0) (e.1 .fro b1))]

def FibrancyComparisonWithBridgeEquiv (N : BridgeEquivInterface)
  (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  : Type
  ≔ codata [
| x .trr.p
  : (a0 : A.0) → eq B.1 (e.1 .to (Af.2 .trr a0)) (Bf.2 .trr (e.0 .to a0))
| x .liftr.p
  : (a0 : A.0)
    → eqd B.1 (b1 ↦ B.2 (e.0 .to a0) b1) (e.1 .to (Af.2 .trr a0))
        (Bf.2 .trr (e.0 .to a0)) (x.2 .trr a0) (e.2 .to (Af.2 .liftr a0))
        (Bf.2 .liftr (e.0 .to a0))
| x .trl.p
  : (a1 : A.1) → eq B.0 (e.0 .to (Af.2 .trl a1)) (Bf.2 .trl (e.1 .to a1))
| x .liftl.p
  : (a1 : A.1)
    → eqd B.0 (b0 ↦ B.2 b0 (e.1 .to a1)) (e.0 .to (Af.2 .trl a1))
        (Bf.2 .trl (e.1 .to a1)) (x.2 .trl a1) (e.2 .to (Af.2 .liftl a1))
        (Bf.2 .liftl (e.1 .to a1))
| x .id.p
  : (b0 : B.0) (b1 : B.1)
    → FibrancyComparisonWithBridgeEquiv N.0
        (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
        (N.0 A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
        (Af.2 .id (e.0 .fro b0) (e.1 .fro b1)) (Bf.2 .id b0 b1) ]

def FibrancyComparison (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B)
  : Type
  ≔ FibrancyComparisonWithBridgeEquiv bridge_equiv A B e Af Bf

def forward_comparison (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  : FibrancyComparison A B e Af (forward_transfer A B e Af)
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
    forward_comparison (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
      (bridge_equiv A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
      (Af.2 .id (e.0 .fro b0) (e.1 .fro b1))]
