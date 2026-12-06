import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/compatible_sections"
import "../boundary/hereditary_inhabitance"
import "backward_transfer"
import "backward_specs"
import "forward_specs"
import "identity_comparison"
import "comparison_observations"

{` A path to a selected dependent pair followed by its inverse is
reflexive as the complete local proof code. No UIP is required. `}
def pair_cancel_self (X : Type) (P : X → Type) (u v : Pair X P)
  (p : eq (Pair X P) u v)
  : eq (PairCode X P u u)
      (pair_encode X P u u
         (eq.cat (Pair X P) u v u p (eq.inv (Pair X P) u v p)))
      (rfl., rfl.)
  ≔ match p [ rfl. ↦ rfl. ]

def IdentityComparisonState (A : Type) (f g : isFibrant A)
  : ComparisonState
  ≔ (A ≔ A, B ≔ A, e ≔ id_eqv A, Af ≔ f, Bf ≔ g)

{` The actual cancellation of a comparison with itself is related
observationally to the actual identity comparison. `}
def common_source_self_obs (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf)
  : ComparisonObsEq (IdentityComparisonState B Bf Bf)
      (comparison_common_source A B e Af Bf Bf w w) (comparison_refl B Bf)
  ≔ [
| .right.p ↦ b ↦
    let s
      ≔ forward_right_spec A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1
          Af.2 in
    let u
      ≔ forward_right_section A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1
          Af.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 in
    pair_cancel_self B.1 (y ↦ B.2 b y) (u .obs b) (s .selected b)
      (path_at s u b)
| .left.p ↦ b ↦
    let s
      ≔ forward_left_spec A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1
          Af.2 in
    let u
      ≔ forward_left_section A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1
          Af.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 in
    pair_cancel_self B.0 (y ↦ B.2 y b) (u .obs b) (s .selected b)
      (path_at s u b)
| .id.p ↦ b0 b1 ↦
    common_source_self_obs (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
      (bridge_equiv A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
      (Af.2 .id (e.0 .fro b0) (e.1 .fro b1)) (Bf.2 .id b0 b1)
      (w.2 .id b0 b1)]

def common_target_self_obs (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf)
  : ComparisonObsEq (IdentityComparisonState A Af Af)
      (comparison_common_target A B e Af Af Bf w w) (comparison_refl A Af)
  ≔ [
| .right.p ↦ a ↦
    let s
      ≔ backward_right_spec A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Bf.0 Bf.1
          Bf.2 in
    let u
      ≔ backward_right_section A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0
          Af.1 Af.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 in
    pair_cancel_self A.1 (y ↦ A.2 a y) (u .obs a) (s .selected a)
      (path_at s u a)
| .left.p ↦ a ↦
    let s
      ≔ backward_left_spec A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Bf.0 Bf.1
          Bf.2 in
    let u
      ≔ backward_left_section A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1
          Af.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 in
    pair_cancel_self A.0 (y ↦ A.2 y a) (u .obs a) (s .selected a)
      (path_at s u a)
| .id.p ↦ a0 a1 ↦
    let b0 ≔ e.0 .to a0 in
    let b1 ≔ e.1 .to a1 in
    let p0 ≔ e.0 .fro_to a0 in
    let p1 ≔ e.1 .fro_to a1 in
    common_target_self_obs (A.2 a0 a1) (B.2 b0 b1)
      (bridge_equiv_at A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 a0 a1 b0 b1 p0
         p1) (Af.2 .id a0 a1) (Bf.2 .id b0 b1)
      (id_compare_at A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2
         Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 a0 a1 b0 b1 p0 p1)]
