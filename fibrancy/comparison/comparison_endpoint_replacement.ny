import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "comparison_observations"
import "identity_comparison"
import "backward_specs"
import "comparison_composition"

{` Rebase the entire local proof pair across arbitrary actual code
states. No outer equality of the higher codata is used. `}
def rebase_code_pair (X0 X1 : Type) (X2 : Br Type X0 X1) (u0 v0 : X0)
  (u1 v1 : X1) (p0 : eq X0 u0 v0) (p1 : eq X1 u1 v1) (w : X2 u0 u1)
  : X2 v0 v1
  ≔ tr2 X0 X1 X2 u0 v0 u1 v1 p0 p1 w

{` Replace both prescribed endpoint CODES of a full relative witness
while keeping the entire bridge of mathematical data fixed. The
present methods are copied from the supplied witness. Fresh local
methods use the given outer proof-pair equalities, and the fresh
identity method recurses directly on the actual child code bridge. `}
def replace_code_bridge (s0 s1 : CodeState) (s2 : Br CodeState s0 s1)
  (u0 : Code s0) (u1 : Code s1) (v0 : Code s0) (v1 : Code s1)
  (h0 : CodeObsEq s0 u0 v0) (h1 : CodeObsEq s1 u1 v1)
  (w : Br Code s2 u0 u1)
  : Br Code s2 v0 v1
  ≔ [
| .trr.1 ↦ w .trr
| .trl.1 ↦ w .trl
| .liftr.1 ↦ w .liftr
| .liftl.1 ↦ w .liftl
| .id.1 ↦ w .id
| .trr.p ⤇ a ⤇
    (rebase_code_pair (ComparisonRightObs s0.0 s0.1 s0.2 a.0)
       (ComparisonRightObs s1.0 s1.1 s1.2 a.1)
       (rel ComparisonRightObs s2.0 s2.1 (sym s2.2) a.2)
       (comparison_right_obs s0.0 s0.1 s0.2 u0.0 u0.1 u0.2 a.0)
       (comparison_right_obs s0.0 s0.1 s0.2 v0.0 v0.1 v0.2 a.0)
       (comparison_right_obs s1.0 s1.1 s1.2 u1.0 u1.1 u1.2 a.1)
       (comparison_right_obs s1.0 s1.1 s1.2 v1.0 v1.1 v1.2 a.1)
       (h0.2 .right a.0) (h1.2 .right a.1)
       (rel comparison_right_obs s2.0 s2.1 (sym s2.2) w.0 w.1 (sym w.2) a.2))
      .fst
| .liftr.p ⤇ a ⤇
    (rebase_code_pair (ComparisonRightObs s0.0 s0.1 s0.2 a.0)
       (ComparisonRightObs s1.0 s1.1 s1.2 a.1)
       (rel ComparisonRightObs s2.0 s2.1 (sym s2.2) a.2)
       (comparison_right_obs s0.0 s0.1 s0.2 u0.0 u0.1 u0.2 a.0)
       (comparison_right_obs s0.0 s0.1 s0.2 v0.0 v0.1 v0.2 a.0)
       (comparison_right_obs s1.0 s1.1 s1.2 u1.0 u1.1 u1.2 a.1)
       (comparison_right_obs s1.0 s1.1 s1.2 v1.0 v1.1 v1.2 a.1)
       (h0.2 .right a.0) (h1.2 .right a.1)
       (rel comparison_right_obs s2.0 s2.1 (sym s2.2) w.0 w.1 (sym w.2) a.2))
      .snd
| .trl.p ⤇ a ⤇
    (rebase_code_pair (ComparisonLeftObs s0.0 s0.1 s0.2 a.0)
       (ComparisonLeftObs s1.0 s1.1 s1.2 a.1)
       (rel ComparisonLeftObs s2.0 s2.1 (sym s2.2) a.2)
       (comparison_left_obs s0.0 s0.1 s0.2 u0.0 u0.1 u0.2 a.0)
       (comparison_left_obs s0.0 s0.1 s0.2 v0.0 v0.1 v0.2 a.0)
       (comparison_left_obs s1.0 s1.1 s1.2 u1.0 u1.1 u1.2 a.1)
       (comparison_left_obs s1.0 s1.1 s1.2 v1.0 v1.1 v1.2 a.1)
       (h0.2 .left a.0) (h1.2 .left a.1)
       (rel comparison_left_obs s2.0 s2.1 (sym s2.2) w.0 w.1 (sym w.2) a.2))
      .fst
| .liftl.p ⤇ a ⤇
    (rebase_code_pair (ComparisonLeftObs s0.0 s0.1 s0.2 a.0)
       (ComparisonLeftObs s1.0 s1.1 s1.2 a.1)
       (rel ComparisonLeftObs s2.0 s2.1 (sym s2.2) a.2)
       (comparison_left_obs s0.0 s0.1 s0.2 u0.0 u0.1 u0.2 a.0)
       (comparison_left_obs s0.0 s0.1 s0.2 v0.0 v0.1 v0.2 a.0)
       (comparison_left_obs s1.0 s1.1 s1.2 u1.0 u1.1 u1.2 a.1)
       (comparison_left_obs s1.0 s1.1 s1.2 v1.0 v1.1 v1.2 a.1)
       (h0.2 .left a.0) (h1.2 .left a.1)
       (rel comparison_left_obs s2.0 s2.1 (sym s2.2) w.0 w.1 (sym w.2) a.2))
      .snd
| .id.p ⤇ b0 b1 ⤇
    replace_code_bridge (code_child_state s0.0 s0.1 s0.2 b0.0 b1.0)
      (code_child_state s1.0 s1.1 s1.2 b0.1 b1.1)
      (rel code_child_state s2.0 s2.1 (sym s2.2) b0.2 b1.2)
      (u0.2 .id b0.0 b1.0) (u1.2 .id b0.1 b1.1) (v0.2 .id b0.0 b1.0)
      (v1.2 .id b0.1 b1.1) (h0.2 .id b0.0 b1.0) (h1.2 .id b0.1 b1.1)
      ((sym w.2) .id.1 b0.2 b1.2)]

{` Given the relative identity comparison with the specified
cancellation codes at its endpoints, composition followed by the
observation rebase restores the independently prescribed endpoints. `}
def post_cancel_relative (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1) (Cf0 : isFibrant B0) (Cf1 : isFibrant B1)
  (Cf2 : Br isFibrant B2 Cf0 Cf1) (w0 : FibIso A0 B0 e0 Af0 Bf0)
  (w1 : FibIso A1 B1 e1 Af1 Bf1) (w2 : Br FibIso A2 B2 e2 Af2 Bf2 w0 w1)
  (v0 : FibIso A0 B0 e0 Af0 Cf0) (v1 : FibIso A1 B1 e1 Af1 Cf1)
  (k2 : Br FibIso B2 B2 (rel id_eqv B2) Bf2 Cf2
          (fib_common_source A0 B0 e0 Af0 Bf0 Cf0 w0 v0)
          (fib_common_source A1 B1 e1 Af1 Bf1 Cf1 w1 v1))
  : Br FibIso A2 B2 e2 Af2 Cf2 v0 v1
  ≔
  let s0 : CodeState ≔ (A ≔ A0, B ≔ B0, e ≔ e0, Af ≔ Af0, Bf ≔ Cf0) in
  let s1 : CodeState ≔ (A ≔ A1, B ≔ B1, e ≔ e1, Af ≔ Af1, Bf ≔ Cf1) in
  let s2 : Br CodeState s0 s1 ≔ (
    A ≔ A2,
    B ≔ B2,
    e ≔ e2,
    Af ≔ Af2,
    Bf ≔ Cf2) in
  let u0
    ≔ fib_postcompose A0 B0 e0 Af0 Bf0 Cf0 w0
        (fib_common_source A0 B0 e0 Af0 Bf0 Cf0 w0 v0) in
  let u1
    ≔ fib_postcompose A1 B1 e1 Af1 Bf1 Cf1 w1
        (fib_common_source A1 B1 e1 Af1 Bf1 Cf1 w1 v1) in
  replace_code_bridge s0 s1 s2 u0 u1 v0 v1
    (post_cancel_obs A0 B0 e0 Af0 Bf0 Cf0 w0 v0)
    (post_cancel_obs A1 B1 e1 Af1 Bf1 Cf1 w1 v1)
    (rel fib_postcompose A2 B2 e2 Af2 Bf2 Cf2 w2 k2)

{` Dual construction. The desired endpoint code is w, and the
supplied bridge is between the two old codes v. `}
def pre_cancel_relative (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Cf0 : isFibrant A0) (Cf1 : isFibrant A1)
  (Cf2 : Br isFibrant A2 Cf0 Cf1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1) (w0 : FibIso A0 B0 e0 Af0 Bf0)
  (w1 : FibIso A1 B1 e1 Af1 Bf1) (v0 : FibIso A0 B0 e0 Cf0 Bf0)
  (v1 : FibIso A1 B1 e1 Cf1 Bf1) (v2 : Br FibIso A2 B2 e2 Cf2 Bf2 v0 v1)
  (k2 : Br FibIso A2 A2 (rel id_eqv A2) Af2 Cf2
          (fib_common_target A0 B0 e0 Af0 Cf0 Bf0 w0 v0)
          (fib_common_target A1 B1 e1 Af1 Cf1 Bf1 w1 v1))
  : Br FibIso A2 B2 e2 Af2 Bf2 w0 w1
  ≔
  let s0 : CodeState ≔ (A ≔ A0, B ≔ B0, e ≔ e0, Af ≔ Af0, Bf ≔ Bf0) in
  let s1 : CodeState ≔ (A ≔ A1, B ≔ B1, e ≔ e1, Af ≔ Af1, Bf ≔ Bf1) in
  let s2 : Br CodeState s0 s1 ≔ (
    A ≔ A2,
    B ≔ B2,
    e ≔ e2,
    Af ≔ Af2,
    Bf ≔ Bf2) in
  let u0
    ≔ fib_precompose A0 B0 e0 Af0 Cf0 Bf0
        (fib_common_target A0 B0 e0 Af0 Cf0 Bf0 w0 v0) v0 in
  let u1
    ≔ fib_precompose A1 B1 e1 Af1 Cf1 Bf1
        (fib_common_target A1 B1 e1 Af1 Cf1 Bf1 w1 v1) v1 in
  replace_code_bridge s0 s1 s2 u0 u1 w0 w1
    (pre_cancel_obs A0 B0 e0 Af0 Cf0 Bf0 w0 v0)
    (pre_cancel_obs A1 B1 e1 Af1 Cf1 Bf1 w1 v1)
    (rel fib_precompose A2 B2 e2 Af2 Cf2 Bf2 k2 v2)

{` Observation equality gives an actual bridge of codes over the
fixed, degenerate bridge of all mathematical data. `}
def code_obs_bridge (s : CodeState) (u v : Code s) (h : CodeObsEq s u v)
  : Br Code (rel s) u v
  ≔ replace_code_bridge s s (rel s) u u u v (code_obs_refl s u) h (rel u)
