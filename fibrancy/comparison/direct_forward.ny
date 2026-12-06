import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "forward_specs"
import "../boundary/compatible_sections"

def direct_forward (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  : Br isFibrant B2 Bf0 Bf1
  ≔ [
| .trr.1 ↦ (rel forward_transfer A2 B2 e2 Af2) .trr
| .trl.1 ↦ (rel forward_transfer A2 B2 e2 Af2) .trl
| .liftr.1 ↦ (rel forward_transfer A2 B2 e2 Af2) .liftr
| .liftl.1 ↦ (rel forward_transfer A2 B2 e2 Af2) .liftl
| .id.1 ↦ (rel forward_transfer A2 B2 e2 Af2) .id
| .trr.p ⤇ b ⤇
    (local_cross
       (forward_right_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2)
       (forward_right_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2)
       (rel forward_right_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Af2.0 Af2.1 (sym Af2.2))
       (forward_right_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (forward_right_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) b.0 b.1 b.2)
      .fst
| .trl.p ⤇ b ⤇
    (local_cross
       (forward_left_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2)
       (forward_left_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2)
       (rel forward_left_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Af2.0 Af2.1 (sym Af2.2))
       (forward_left_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (forward_left_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) b.0 b.1 b.2)
      .fst
| .liftr.p ⤇ b ⤇
    (local_cross
       (forward_right_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2)
       (forward_right_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2)
       (rel forward_right_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Af2.0 Af2.1 (sym Af2.2))
       (forward_right_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (forward_right_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) b.0 b.1 b.2)
      .snd
| .liftl.p ⤇ b ⤇
    (local_cross
       (forward_left_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2)
       (forward_left_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2)
       (rel forward_left_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Af2.0 Af2.1 (sym Af2.2))
       (forward_left_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (forward_left_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) b.0 b.1 b.2)
      .snd
| .id.p ⤇ b0 b1 ⤇
    direct_forward (A0.2 (e0.0 .fro b0.0) (e0.1 .fro b1.0))
      (A1.2 (e1.0 .fro b0.1) (e1.1 .fro b1.1)) (B0.2 b0.0 b1.0)
      (B1.2 b0.1 b1.1) (sym A2.2 (e2.0 .fro b0.2) (e2.1 .fro b1.2))
      (sym B2.2 b0.2 b1.2)
      (bridge_equiv A0.0 A0.1 A0.2 B0.0 B0.1 B0.2 e0.0 e0.1 e0.2 b0.0 b1.0)
      (bridge_equiv A1.0 A1.1 A1.2 B1.0 B1.1 B1.2 e1.0 e1.1 e1.2 b0.1 b1.1)
      (rel bridge_equiv A2.0 A2.1 (sym A2.2) B2.0 B2.1 (sym B2.2) e2.0 e2.1
         (sym e2.2) b0.2 b1.2)
      (Af0.2 .id (e0.0 .fro b0.0) (e0.1 .fro b1.0))
      (Af1.2 .id (e1.0 .fro b0.1) (e1.1 .fro b1.1))
      (sym Af2.2 .id.1 (e2.0 .fro b0.2) (e2.1 .fro b1.2))
      (Bf0.2 .id b0.0 b1.0) (Bf1.2 .id b0.1 b1.1) (w0.2 .id b0.0 b1.0)
      (w1.2 .id b0.1 b1.1)]

def direct_forward_lift (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  : Br FibrancyComparison A2 B2 e2 Af2
      (direct_forward A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1)
      w0 w1
  ≔ [
| .trr.1 ↦ (rel forward_comparison A2 B2 e2 Af2) .trr
| .trl.1 ↦ (rel forward_comparison A2 B2 e2 Af2) .trl
| .liftr.1 ↦ (rel forward_comparison A2 B2 e2 Af2) .liftr
| .liftl.1 ↦ (rel forward_comparison A2 B2 e2 Af2) .liftl
| .id.1 ↦ (rel forward_comparison A2 B2 e2 Af2) .id
| .trr.p ⤇ a ⤇
    (local_cross_lift
       (forward_right_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2)
       (forward_right_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2)
       (rel forward_right_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Af2.0 Af2.1 (sym Af2.2))
       (forward_right_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (forward_right_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0 a.1 a.2)
      .fst
| .trl.p ⤇ a ⤇
    (local_cross_lift
       (forward_left_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2)
       (forward_left_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2)
       (rel forward_left_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Af2.0 Af2.1 (sym Af2.2))
       (forward_left_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (forward_left_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0 a.1 a.2)
      .fst
| .liftr.p ⤇ a ⤇
    (local_cross_lift
       (forward_right_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2)
       (forward_right_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2)
       (rel forward_right_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Af2.0 Af2.1 (sym Af2.2))
       (forward_right_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (forward_right_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0 a.1 a.2)
      .snd
| .liftl.p ⤇ a ⤇
    (local_cross_lift
       (forward_left_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2)
       (forward_left_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2)
       (rel forward_left_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Af2.0 Af2.1 (sym Af2.2))
       (forward_left_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (forward_left_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0 a.1 a.2)
      .snd
| .id.p ⤇ b0 b1 ⤇
    direct_forward_lift (A0.2 (e0.0 .fro b0.0) (e0.1 .fro b1.0))
      (A1.2 (e1.0 .fro b0.1) (e1.1 .fro b1.1)) (B0.2 b0.0 b1.0)
      (B1.2 b0.1 b1.1) (sym A2.2 (e2.0 .fro b0.2) (e2.1 .fro b1.2))
      (sym B2.2 b0.2 b1.2)
      (bridge_equiv A0.0 A0.1 A0.2 B0.0 B0.1 B0.2 e0.0 e0.1 e0.2 b0.0 b1.0)
      (bridge_equiv A1.0 A1.1 A1.2 B1.0 B1.1 B1.2 e1.0 e1.1 e1.2 b0.1 b1.1)
      (rel bridge_equiv A2.0 A2.1 (sym A2.2) B2.0 B2.1 (sym B2.2) e2.0 e2.1
         (sym e2.2) b0.2 b1.2)
      (Af0.2 .id (e0.0 .fro b0.0) (e0.1 .fro b1.0))
      (Af1.2 .id (e1.0 .fro b0.1) (e1.1 .fro b1.1))
      (sym Af2.2 .id.1 (e2.0 .fro b0.2) (e2.1 .fro b1.2))
      (Bf0.2 .id b0.0 b1.0) (Bf1.2 .id b0.1 b1.1) (w0.2 .id b0.0 b1.0)
      (w1.2 .id b0.1 b1.1)]
