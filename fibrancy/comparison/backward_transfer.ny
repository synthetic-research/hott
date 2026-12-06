import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "lift_alignment"
import "../foundations/inverse"

{` bridge_equiv_at is bridge_equiv with a change of source endpoints along outer identity. `}
def bridge_equiv_at (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (a0 : A0) (a1 : A1) (b0 : B0) (b1 : B1)
  (p0 : eq A0 (e0 .fro b0) a0) (p1 : eq A1 (e1 .fro b1) a1)
  : Eqv (A2 a0 a1) (B2 b0 b1)
  ≔ match p0, p1 [
| rfl., rfl. ↦ bridge_equiv A0 A1 A2 B0 B1 B2 e0 e1 e2 b0 b1]

def backward_transfer (A B : Type) (e : Eqv A B) (Bf : isFibrant B)
  : isFibrant A
  ≔ [
| .trr.p ↦ a0 ↦ e.1 .fro (Bf.2 .trr (e.0 .to a0))
| .trl.p ↦ a1 ↦ e.0 .fro (Bf.2 .trl (e.1 .to a1))
| .liftr.p ↦ a0 ↦
    pull_right A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 a0
      (Bf.2 .trr (e.0 .to a0)) (Bf.2 .liftr (e.0 .to a0))
| .liftl.p ↦ a1 ↦
    pull_left A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 a1
      (Bf.2 .trl (e.1 .to a1)) (Bf.2 .liftl (e.1 .to a1))
| .id.p ↦ a0 a1 ↦
    backward_transfer (A.2 a0 a1) (B.2 (e.0 .to a0) (e.1 .to a1))
      (bridge_equiv_at A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 a0 a1
         (e.0 .to a0) (e.1 .to a1) (e.0 .fro_to a0) (e.1 .fro_to a1))
      (Bf.2 .id (e.0 .to a0) (e.1 .to a1))]

def ap_two (A B D : Type) (f : A → B → D) (a a' : A) (b b' : B)
  (p : eq A a a') (q : eq B b b')
  : eq D (f a b) (f a' b')
  ≔ match p, q [ rfl., rfl. ↦ rfl. ]

{` Generalise the comparison by an outer path in the source witness. The recursive
call now receives the boundary change as input, rather than transporting its output. `}
def backward_comparison_at (A B : Type) (e : Eqv A B) (Bf : isFibrant B)
  (Af : isFibrant A) (h : eq (isFibrant A) (backward_transfer A B e Bf) Af)
  : FibrancyComparison A B e Af Bf
  ≔ match h [
| rfl. ↦ [
  | .trr.p ↦ a0 ↦ e.1 .to_fro (Bf.2 .trr (e.0 .to a0))
  | .trl.p ↦ a1 ↦ e.0 .to_fro (Bf.2 .trl (e.1 .to a1))
  | .liftr.p ↦ a0 ↦
      pull_right_compare A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 a0
        (Bf.2 .trr (e.0 .to a0)) (Bf.2 .liftr (e.0 .to a0))
  | .liftl.p ↦ a1 ↦
      pull_left_compare A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 a1
        (Bf.2 .trl (e.1 .to a1)) (Bf.2 .liftl (e.1 .to a1))
  | .id.p ↦ b0 b1 ↦
      let a0 ≔ e.0 .fro b0 in
      let a1 ≔ e.1 .fro b1 in
      let X ≔ A.2 a0 a1 in
      let Y ≔ B.2 b0 b1 in
      let D ≔ isFibrant X in
      let F0 ≔ Fibre B.0 A.0 (e.0 .fro) a0 in
      let F1 ≔ Fibre B.1 A.1 (e.1 .fro) a1 in
      let H : F0 → F1 → D
        ≔ z0 z1 ↦
          backward_transfer X (B.2 (z0 .fst) (z1 .fst))
            (bridge_equiv_at A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 a0 a1
               (z0 .fst) (z1 .fst) (z0 .snd) (z1 .snd))
            (Bf.2 .id (z0 .fst) (z1 .fst)) in
      let c0 ≔ eqv_fibre B.0 A.0 (inverse_eqv A.0 B.0 e.0) a0 in
      let c1 ≔ eqv_fibre B.1 A.1 (inverse_eqv A.1 B.1 e.1) a1 in
      let z0 : F0 ≔ (b0, rfl.) in
      let z1 : F1 ≔ (b1, rfl.) in
      let E ≔ bridge_equiv A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1 in
      let p
        ≔ ap_two F0 F1 D H z0 (c0 .centre) z1 (c1 .centre)
            (c0 .contract z0) (c1 .contract z1) in
      backward_comparison_at X Y E (Bf.2 .id b0 b1)
        (H (c0 .centre) (c1 .centre)) p]]

def backward_comparison (A B : Type) (e : Eqv A B) (Bf : isFibrant B)
  : FibrancyComparison A B e (backward_transfer A B e Bf) Bf
  ≔ backward_comparison_at A B e Bf (backward_transfer A B e Bf) rfl.

{` The four ordinary fields of the desired bisimulation; deliberately not its higher field. `}
def ComparisonLifts (A B : Type) (e : Eqv A B) : Type ≔ sig (
  trr : isFibrant A → isFibrant B,
  liftr : (Af : isFibrant A) → FibrancyComparison A B e Af (trr Af),
  trl : isFibrant B → isFibrant A,
  liftl : (Bf : isFibrant B) → FibrancyComparison A B e (trl Bf) Bf )

def comparison_lifts (A B : Type) (e : Eqv A B) : ComparisonLifts A B e ≔ (
  trr ≔ forward_transfer A B e,
  liftr ≔ forward_comparison A B e,
  trl ≔ backward_transfer A B e,
  liftl ≔ backward_comparison A B e)
