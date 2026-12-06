import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "backward_specs"
import "backward_transfer"
import "../foundations/contraction"
import "../foundations/inverse"
import "../foundations/dependent_equality"
import "../boundary/compatible_sections"
import "selections"

def direct_backward (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1) (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  : Br isFibrant A2 Af0 Af1
  ≔ [
| .trr.1 ↦ (rel backward_transfer A2 B2 e2 Bf2) .trr
| .trl.1 ↦ (rel backward_transfer A2 B2 e2 Bf2) .trl
| .liftr.1 ↦ (rel backward_transfer A2 B2 e2 Bf2) .liftr
| .liftl.1 ↦ (rel backward_transfer A2 B2 e2 Bf2) .liftl
| .id.1 ↦ (rel backward_transfer A2 B2 e2 Bf2) .id
| .trr.p ⤇ a ⤇
    (local_cross
       (backward_right_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Bf0.0 Bf0.1 Bf0.2)
       (backward_right_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Bf1.0 Bf1.1 Bf1.2)
       (rel backward_right_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Bf2.0 Bf2.1 (sym Bf2.2))
       (backward_right_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (backward_right_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0 a.1 a.2)
      .fst
| .trl.p ⤇ a ⤇
    (local_cross
       (backward_left_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Bf0.0 Bf0.1 Bf0.2)
       (backward_left_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Bf1.0 Bf1.1 Bf1.2)
       (rel backward_left_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Bf2.0 Bf2.1 (sym Bf2.2))
       (backward_left_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (backward_left_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0 a.1 a.2)
      .fst
| .liftr.p ⤇ a ⤇
    (local_cross
       (backward_right_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Bf0.0 Bf0.1 Bf0.2)
       (backward_right_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Bf1.0 Bf1.1 Bf1.2)
       (rel backward_right_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Bf2.0 Bf2.1 (sym Bf2.2))
       (backward_right_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (backward_right_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0 a.1 a.2)
      .snd
| .liftl.p ⤇ a ⤇
    (local_cross
       (backward_left_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Bf0.0 Bf0.1 Bf0.2)
       (backward_left_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Bf1.0 Bf1.1 Bf1.2)
       (rel backward_left_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
          e2.0 e2.1 (sym e2.2) Bf2.0 Bf2.1 (sym Bf2.2))
       (backward_left_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
          Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
       (backward_left_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
          Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0 a.1 a.2)
      .snd
| .id.p ⤇ a0 a1 ⤇
    direct_backward (A0.2 a0.0 a1.0) (A1.2 a0.1 a1.1)
      (B0.2 (e0.0 .to a0.0) (e0.1 .to a1.0))
      (B1.2 (e1.0 .to a0.1) (e1.1 .to a1.1)) (sym A2.2 a0.2 a1.2)
      (sym B2.2 (e2.0 .to a0.2) (e2.1 .to a1.2))
      (bridge_equiv_at A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2 a0.0
         a1.0 (e0.0 .to a0.0) (e0.1 .to a1.0) (e0.0 .fro_to a0.0)
         (e0.1 .fro_to a1.0))
      (bridge_equiv_at A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2 a0.1
         a1.1 (e1.0 .to a0.1) (e1.1 .to a1.1) (e1.0 .fro_to a0.1)
         (e1.1 .fro_to a1.1))
      (rel bridge_equiv_at A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2) e2.0
         e2.1 (sym e2.2) a0.2 a1.2 (e2.0 .to a0.2) (e2.1 .to a1.2)
         (e2.0 .fro_to a0.2) (e2.1 .fro_to a1.2)) (Af0.2 .id a0.0 a1.0)
      (Af1.2 .id a0.1 a1.1) (Bf0.2 .id (e0.0 .to a0.0) (e0.1 .to a1.0))
      (Bf1.2 .id (e1.0 .to a0.1) (e1.1 .to a1.1))
      (sym Bf2.2 .id.1 (e2.0 .to a0.2) (e2.1 .to a1.2))
      (id_compare_at A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2 Af0.0
         Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2 a0.0 a1.0
         (e0.0 .to a0.0) (e0.1 .to a1.0) (e0.0 .fro_to a0.0)
         (e0.1 .fro_to a1.0))
      (id_compare_at A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2 Af1.0
         Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2 a0.1 a1.1
         (e1.0 .to a0.1) (e1.1 .to a1.1) (e1.0 .fro_to a0.1)
         (e1.1 .fro_to a1.1))]

def direct_backward_lift_at (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1) (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (Af2 : Br isFibrant A2 Af0 Af1)
  (h : eq (Br isFibrant A2 Af0 Af1)
         (direct_backward A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Bf0 Bf1 Bf2 w0
            w1) Af2)
  : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1
  ≔ match h [
| rfl. ↦ [
  | .trr.1 ↦ (rel backward_comparison A2 B2 e2 Bf2) .trr
  | .trl.1 ↦ (rel backward_comparison A2 B2 e2 Bf2) .trl
  | .liftr.1 ↦ (rel backward_comparison A2 B2 e2 Bf2) .liftr
  | .liftl.1 ↦ (rel backward_comparison A2 B2 e2 Bf2) .liftl
  | .id.1 ↦ (rel backward_comparison A2 B2 e2 Bf2) .id
  | .trr.p ⤇ a ⤇
      (local_cross_lift
         (backward_right_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
            Bf0.0 Bf0.1 Bf0.2)
         (backward_right_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
            Bf1.0 Bf1.1 Bf1.2)
         (rel backward_right_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
            e2.0 e2.1 (sym e2.2) Bf2.0 Bf2.1 (sym Bf2.2))
         (backward_right_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1
            e0.2 Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
         (backward_right_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1
            e1.2 Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0
         a.1 a.2) .fst
  | .trl.p ⤇ a ⤇
      (local_cross_lift
         (backward_left_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
            Bf0.0 Bf0.1 Bf0.2)
         (backward_left_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
            Bf1.0 Bf1.1 Bf1.2)
         (rel backward_left_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
            e2.0 e2.1 (sym e2.2) Bf2.0 Bf2.1 (sym Bf2.2))
         (backward_left_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1
            e0.2 Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
         (backward_left_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1
            e1.2 Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0
         a.1 a.2) .fst
  | .liftr.p ⤇ a ⤇
      (local_cross_lift
         (backward_right_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
            Bf0.0 Bf0.1 Bf0.2)
         (backward_right_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
            Bf1.0 Bf1.1 Bf1.2)
         (rel backward_right_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
            e2.0 e2.1 (sym e2.2) Bf2.0 Bf2.1 (sym Bf2.2))
         (backward_right_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1
            e0.2 Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
         (backward_right_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1
            e1.2 Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0
         a.1 a.2) .snd
  | .liftl.p ⤇ a ⤇
      (local_cross_lift
         (backward_left_spec A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2
            Bf0.0 Bf0.1 Bf0.2)
         (backward_left_spec A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2
            Bf1.0 Bf1.1 Bf1.2)
         (rel backward_left_spec A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
            e2.0 e2.1 (sym e2.2) Bf2.0 Bf2.1 (sym Bf2.2))
         (backward_left_section A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1
            e0.2 Af0.0 Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2)
         (backward_left_section A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1
            e1.2 Af1.0 Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2) a.0
         a.1 a.2) .snd
  | .id.p ⤇ b0 b1 ⤇
      let a00 ≔ e0.0 .fro b0.0 in
      let a01 ≔ e1.0 .fro b0.1 in
      let a02 ≔ e2.0 .fro b0.2 in
      let a10 ≔ e0.1 .fro b1.0 in
      let a11 ≔ e1.1 .fro b1.1 in
      let a12 ≔ e2.1 .fro b1.2 in
      let X0 ≔ A0.2 a00 a10 in
      let X1 ≔ A1.2 a01 a11 in
      let X2 ≔ sym A2.2 a02 a12 in
      let U0 ≔ Af0.2 .id a00 a10 in
      let U1 ≔ Af1.2 .id a01 a11 in
      let D ≔ Br isFibrant X2 U0 U1 in
      let F0
        ≔ Selection A0.0 A1.0 B0.0 B1.0 A2.0 B2.0 e0.0 e1.0 e2.0 a00 a01
            a02 in
      let F1
        ≔ Selection A0.1 A1.1 B0.1 B1.1 A2.1 B2.1 e0.1 e1.1 e2.1 a10 a11
            a12 in
      let H : F0 → F1 → D ≔ z0 z1 ↦
        let c00 ≔ z0 .fst .fst in
        let c01 ≔ z0 .snd .fst .fst in
        let c02 ≔ z0 .snd .snd .fst in
        let c10 ≔ z1 .fst .fst in
        let c11 ≔ z1 .snd .fst .fst in
        let c12 ≔ z1 .snd .snd .fst in
        let p00 ≔ z0 .fst .snd in
        let p01 ≔ z0 .snd .fst .snd in
        let p02 ≔ z0 .snd .snd .snd in
        let p10 ≔ z1 .fst .snd in
        let p11 ≔ z1 .snd .fst .snd in
        let p12 ≔ z1 .snd .snd .snd in
        direct_backward X0 X1 (B0.2 c00 c10) (B1.2 c01 c11) X2
          (sym B2.2 c02 c12)
          (bridge_equiv_at A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2 a00
             a10 c00 c10 p00 p10)
          (bridge_equiv_at A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2 a01
             a11 c01 c11 p01 p11)
          (rel bridge_equiv_at A2.0 A2.1 B2.0 B2.1 (sym A2.2) (sym B2.2)
             e2.0 e2.1 (sym e2.2) a02 a12 c02 c12 p02 p12) U0 U1
          (Bf0.2 .id c00 c10) (Bf1.2 .id c01 c11) (sym Bf2.2 .id.1 c02 c12)
          (id_compare_at A0.0 A0.1 B0.0 B0.1 A0.2 B0.2 e0.0 e0.1 e0.2 Af0.0
             Af0.1 Af0.2 Bf0.0 Bf0.1 Bf0.2 w0.0 w0.1 w0.2 a00 a10 c00 c10
             p00 p10)
          (id_compare_at A1.0 A1.1 B1.0 B1.1 A1.2 B1.2 e1.0 e1.1 e1.2 Af1.0
             Af1.1 Af1.2 Bf1.0 Bf1.1 Bf1.2 w1.0 w1.1 w1.2 a01 a11 c01 c11
             p01 p11) in
      let z0
        ≔ required_boundary A0.0 A1.0 B0.0 B1.0 A2.0 B2.0 e0.0 e1.0 e2.0
            b0.0 b0.1 b0.2 in
      let z1
        ≔ required_boundary A0.1 A1.1 B0.1 B1.1 A2.1 B2.1 e0.1 e1.1 e2.1
            b1.0 b1.1 b1.2 in
      let v0
        ≔ selected_boundary A0.0 A1.0 B0.0 B1.0 A2.0 B2.0 e0.0 e1.0 e2.0
            a00 a01 a02 in
      let v1
        ≔ selected_boundary A0.1 A1.1 B0.1 B1.1 A2.1 B2.1 e0.1 e1.1 e2.1
            a10 a11 a12 in
      let p
        ≔ ap_two F0 F1 D H z0 v0 z1 v1
            (selection_path A0.0 A1.0 B0.0 B1.0 A2.0 B2.0 e0.0 e1.0 e2.0
               b0.0 b0.1 b0.2)
            (selection_path A0.1 A1.1 B0.1 B1.1 A2.1 B2.1 e0.1 e1.1 e2.1
               b1.0 b1.1 b1.2) in
      direct_backward_lift_at X0 X1 (B0.2 b0.0 b1.0) (B1.2 b0.1 b1.1) X2
        (sym B2.2 b0.2 b1.2)
        (bridge_equiv A0.0 A0.1 A0.2 B0.0 B0.1 B0.2 e0.0 e0.1 e0.2 b0.0
           b1.0)
        (bridge_equiv A1.0 A1.1 A1.2 B1.0 B1.1 B1.2 e1.0 e1.1 e1.2 b0.1
           b1.1)
        (rel bridge_equiv A2.0 A2.1 (sym A2.2) B2.0 B2.1 (sym B2.2) e2.0
           e2.1 (sym e2.2) b0.2 b1.2) U0 U1 (Bf0.2 .id b0.0 b1.0)
        (Bf1.2 .id b0.1 b1.1) (sym Bf2.2 .id.1 b0.2 b1.2)
        (w0.2 .id b0.0 b1.0) (w1.2 .id b0.1 b1.1) (H v0 v1) p]]

def direct_backward_lift (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1) (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  : Br FibrancyComparison A2 B2 e2
      (direct_backward A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Bf0 Bf1 Bf2 w0 w1)
      Bf2 w0 w1
  ≔ direct_backward_lift_at A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Bf0 Bf1 Bf2
      w0 w1
      (direct_backward A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Bf0 Bf1 Bf2 w0 w1)
      rfl.
