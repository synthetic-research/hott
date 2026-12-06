import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../foundations/inverse"
import "../boundary/hereditary_inhabitance"
import "backward_transfer"
import "backward_specs"
import "identity_comparison"
import "comparison_composition"
import "cancellation_coherence"

{` All mathematical data, including the two fibrancy witnesses, remain
fixed when comparing two codes. `}
def CodeState : Type ≔ sig (
  A : Type,
  B : Type,
  e : Eqv A B,
  Af : isFibrant A,
  Bf : isFibrant B )

def Code (s : CodeState) : Type
  ≔ FibIso (s .A) (s .B) (s .e) (s .Af) (s .Bf)

def ComparisonRightObs (s0 s1 : CodeState) (s2 : Br CodeState s0 s1)
  (a : s0 .A)
  : Type
  ≔ PairCode (s1 .B) (b ↦ s2 .B (s0 .e .to a) b)
      (s1 .e .to (s2 .Af .trr a), s2 .e .to (s2 .Af .liftr a))
      (s2 .Bf .trr (s0 .e .to a), s2 .Bf .liftr (s0 .e .to a))

def ComparisonLeftObs (s0 s1 : CodeState) (s2 : Br CodeState s0 s1)
  (a : s1 .A)
  : Type
  ≔ PairCode (s0 .B) (b ↦ s2 .B b (s1 .e .to a))
      (s0 .e .to (s2 .Af .trl a), s2 .e .to (s2 .Af .liftl a))
      (s2 .Bf .trl (s1 .e .to a), s2 .Bf .liftl (s1 .e .to a))

def comparison_right_obs (s0 s1 : CodeState) (s2 : Br CodeState s0 s1)
  (u0 : Code s0) (u1 : Code s1) (u2 : Br Code s2 u0 u1) (a : s0 .A)
  : ComparisonRightObs s0 s1 s2 a
  ≔ (u2 .trr a, u2 .liftr a)

def comparison_left_obs (s0 s1 : CodeState) (s2 : Br CodeState s0 s1)
  (u0 : Code s0) (u1 : Code s1) (u2 : Br Code s2 u0 u1) (a : s1 .A)
  : ComparisonLeftObs s0 s1 s2 a
  ≔ (u2 .trl a, u2 .liftl a)

def code_child_state (s0 s1 : CodeState) (s2 : Br CodeState s0 s1)
  (b0 : s0 .B) (b1 : s1 .B)
  : CodeState
  ≔ (
  A ≔ s2 .A (s0 .e .fro b0) (s1 .e .fro b1),
  B ≔ s2 .B b0 b1,
  e ≔
    next (s0 .A) (s1 .A) (s2 .A) (s0 .B) (s1 .B) (s2 .B) (s0 .e) (s1 .e)
      (s2 .e) b0 b1,
  Af ≔ s2 .Af .id (s0 .e .fro b0) (s1 .e .fro b1),
  Bf ≔ s2 .Bf .id b0 b1)

{` A recursively specified equality of complete local proof pairs.
It is not outer equality of the codata, or a generic extensionality axiom. `}
def CodeObsEq (s : CodeState) (u v : Code s) : Type ≔ codata [
| h .right.p
  : (a : s.0 .A)
    → eq (ComparisonRightObs s.0 s.1 s.2 a)
        (comparison_right_obs s.0 s.1 s.2 u.0 u.1 u.2 a)
        (comparison_right_obs s.0 s.1 s.2 v.0 v.1 v.2 a)
| h .left.p
  : (a : s.1 .A)
    → eq (ComparisonLeftObs s.0 s.1 s.2 a)
        (comparison_left_obs s.0 s.1 s.2 u.0 u.1 u.2 a)
        (comparison_left_obs s.0 s.1 s.2 v.0 v.1 v.2 a)
| h .id.p
  : (b0 : s.0 .B) (b1 : s.1 .B)
    → CodeObsEq (code_child_state s.0 s.1 s.2 b0 b1) (u.2 .id b0 b1)
        (v.2 .id b0 b1) ]

def code_obs_refl (s : CodeState) (u : Code s) : CodeObsEq s u u ≔ [
| .right.p ↦ a ↦ rfl.
| .left.p ↦ a ↦ rfl.
| .id.p ↦ b0 b1 ↦
    code_obs_refl (code_child_state s.0 s.1 s.2 b0 b1) (u.2 .id b0 b1)]

def code_obs_inv (s : CodeState) (u v : Code s) (h : CodeObsEq s u v)
  : CodeObsEq s v u
  ≔ [
| .right.p ↦ a ↦
    eq.inv (ComparisonRightObs s.0 s.1 s.2 a)
      (comparison_right_obs s.0 s.1 s.2 u.0 u.1 u.2 a)
      (comparison_right_obs s.0 s.1 s.2 v.0 v.1 v.2 a) (h.2 .right a)
| .left.p ↦ a ↦
    eq.inv (ComparisonLeftObs s.0 s.1 s.2 a)
      (comparison_left_obs s.0 s.1 s.2 u.0 u.1 u.2 a)
      (comparison_left_obs s.0 s.1 s.2 v.0 v.1 v.2 a) (h.2 .left a)
| .id.p ↦ b0 b1 ↦
    code_obs_inv (code_child_state s.0 s.1 s.2 b0 b1) (u.2 .id b0 b1)
      (v.2 .id b0 b1) (h.2 .id b0 b1)]

def code_obs_cat (s : CodeState) (u v w : Code s) (h : CodeObsEq s u v)
  (k : CodeObsEq s v w)
  : CodeObsEq s u w
  ≔ [
| .right.p ↦ a ↦
    eq.cat (ComparisonRightObs s.0 s.1 s.2 a)
      (comparison_right_obs s.0 s.1 s.2 u.0 u.1 u.2 a)
      (comparison_right_obs s.0 s.1 s.2 v.0 v.1 v.2 a)
      (comparison_right_obs s.0 s.1 s.2 w.0 w.1 w.2 a) (h.2 .right a)
      (k.2 .right a)
| .left.p ↦ a ↦
    eq.cat (ComparisonLeftObs s.0 s.1 s.2 a)
      (comparison_left_obs s.0 s.1 s.2 u.0 u.1 u.2 a)
      (comparison_left_obs s.0 s.1 s.2 v.0 v.1 v.2 a)
      (comparison_left_obs s.0 s.1 s.2 w.0 w.1 w.2 a) (h.2 .left a)
      (k.2 .left a)
| .id.p ↦ b0 b1 ↦
    code_obs_cat (code_child_state s.0 s.1 s.2 b0 b1) (u.2 .id b0 b1)
      (v.2 .id b0 b1) (w.2 .id b0 b1) (h.2 .id b0 b1) (k.2 .id b0 b1)]

{` This is a full recursive observation law for common-source
cancellation, not just the local triangle at one dimension. `}
def post_cancel_obs (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf Cf : isFibrant B) (w : FibIso A B e Af Bf) (v : FibIso A B e Af Cf)
  : CodeObsEq (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af, Bf ≔ Cf)
      (fib_postcompose A B e Af Bf Cf w
         (fib_common_source A B e Af Bf Cf w v)) v
  ≔ [
| .right.p ↦ a ↦
    common_source_right_triangle A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0
      Af.1 Af.2 Bf.0 Bf.1 Bf.2 Cf.0 Cf.1 Cf.2 w.0 w.1 w.2 v.0 v.1 v.2 a
| .left.p ↦ a ↦
    common_source_left_triangle A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0
      Af.1 Af.2 Bf.0 Bf.1 Bf.2 Cf.0 Cf.1 Cf.2 w.0 w.1 w.2 v.0 v.1 v.2 a
| .id.p ↦ b0 b1 ↦
    post_cancel_obs (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
      (next A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
      (Af.2 .id (e.0 .fro b0) (e.1 .fro b1)) (Bf.2 .id b0 b1)
      (Cf.2 .id b0 b1) (w.2 .id b0 b1) (v.2 .id b0 b1)]

{` The reverse cancellation's child is chosen at the image inputs.
Use the full contractible inverse-input fibres to align this choice
with the actual inverse images of the prescribed B inputs. `}
def common_target_child_path (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Cf0 : isFibrant A0) (Cf1 : isFibrant A1)
  (Cf2 : Br isFibrant A2 Cf0 Cf1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1) (w0 : FibIso A0 B0 e0 Af0 Bf0)
  (w1 : FibIso A1 B1 e1 Af1 Bf1) (w2 : Br FibIso A2 B2 e2 Af2 Bf2 w0 w1)
  (v0 : FibIso A0 B0 e0 Cf0 Bf0) (v1 : FibIso A1 B1 e1 Cf1 Bf1)
  (v2 : Br FibIso A2 B2 e2 Cf2 Bf2 v0 v1) (b0 : B0) (b1 : B1)
  : let a0 ≔ e0 .fro b0 in
    let a1 ≔ e1 .fro b1 in
    let X ≔ A2 a0 a1 in
    let Y ≔ B2 b0 b1 in
    let E ≔ next A0 A1 A2 B0 B1 B2 e0 e1 e2 b0 b1 in
    eq (FibIso X X (id_eqv X) (Af2 .id a0 a1) (Cf2 .id a0 a1))
      (fib_common_target X Y E (Af2 .id a0 a1) (Cf2 .id a0 a1)
         (Bf2 .id b0 b1) (w2 .id b0 b1) (v2 .id b0 b1))
      ((rel fib_common_target A2 B2 e2 Af2 Cf2 Bf2 w2 v2) .id a0 a1)
  ≔
  let a0 ≔ e0 .fro b0 in
  let a1 ≔ e1 .fro b1 in
  let X ≔ A2 a0 a1 in
  let D ≔ FibIso X X (id_eqv X) (Af2 .id a0 a1) (Cf2 .id a0 a1) in
  let F0 ≔ Fibre B0 A0 (e0 .fro) a0 in
  let F1 ≔ Fibre B1 A1 (e1 .fro) a1 in
  let H : F0 → F1 → D
    ≔ z0 z1 ↦
      fib_common_target X (B2 (z0 .fst) (z1 .fst))
        (next_at A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 (z0 .fst) (z1 .fst)
           (z0 .snd) (z1 .snd)) (Af2 .id a0 a1) (Cf2 .id a0 a1)
        (Bf2 .id (z0 .fst) (z1 .fst))
        (id_compare_at A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 Bf2
           w0 w1 w2 a0 a1 (z0 .fst) (z1 .fst) (z0 .snd) (z1 .snd))
        (id_compare_at A0 A1 B0 B1 A2 B2 e0 e1 e2 Cf0 Cf1 Cf2 Bf0 Bf1 Bf2
           v0 v1 v2 a0 a1 (z0 .fst) (z1 .fst) (z0 .snd) (z1 .snd)) in
  let c0 ≔ eqv_fibre B0 A0 (inverse_eqv A0 B0 e0) a0 in
  let c1 ≔ eqv_fibre B1 A1 (inverse_eqv A1 B1 e1) a1 in
  let z0 : F0 ≔ (b0, rfl.) in
  let z1 : F1 ≔ (b1, rfl.) in
  ap_two F0 F1 D H z0 (c0 .centre) z1 (c1 .centre) (c0 .contract z0)
    (c1 .contract z1)

{` Carry the child alignment as an input to recursion. The output
comparison observation is not transported after a recursive call. `}
def pre_cancel_obs_at (A B : Type) (e : Eqv A B) (Af Cf : isFibrant A)
  (Bf : isFibrant B) (w : FibIso A B e Af Bf) (v : FibIso A B e Cf Bf)
  (k : FibIso A A (id_eqv A) Af Cf)
  (p : eq (FibIso A A (id_eqv A) Af Cf)
         (fib_common_target A B e Af Cf Bf w v) k)
  : CodeObsEq (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af, Bf ≔ Bf)
      (fib_precompose A B e Af Cf Bf k v) w
  ≔ match p [
| rfl. ↦ [
  | .right.p ↦ a ↦
      common_target_right_triangle A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0
        Af.1 Af.2 Cf.0 Cf.1 Cf.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 v.0 v.1 v.2 a
  | .left.p ↦ a ↦
      common_target_left_triangle A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0
        Af.1 Af.2 Cf.0 Cf.1 Cf.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 v.0 v.1 v.2 a
  | .id.p ↦ b0 b1 ↦
      let a0 ≔ e.0 .fro b0 in
      let a1 ≔ e.1 .fro b1 in
      pre_cancel_obs_at (A.2 a0 a1) (B.2 b0 b1)
        (next A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1) (Af.2 .id a0 a1)
        (Cf.2 .id a0 a1) (Bf.2 .id b0 b1) (w.2 .id b0 b1) (v.2 .id b0 b1)
        ((rel fib_common_target A.2 B.2 e.2 Af.2 Cf.2 Bf.2 w.2 v.2) .id a0
           a1)
        (common_target_child_path A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0
           Af.1 Af.2 Cf.0 Cf.1 Cf.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 v.0 v.1 v.2
           b0 b1)]]

def pre_cancel_obs (A B : Type) (e : Eqv A B) (Af Cf : isFibrant A)
  (Bf : isFibrant B) (w : FibIso A B e Af Bf) (v : FibIso A B e Cf Bf)
  : CodeObsEq (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af, Bf ≔ Bf)
      (fib_precompose A B e Af Cf Bf (fib_common_target A B e Af Cf Bf w v)
         v) w
  ≔ pre_cancel_obs_at A B e Af Cf Bf w v
      (fib_common_target A B e Af Cf Bf w v) rfl.

{` Unit at every complete local observation and actual recursive child.
This does not assert the rejected judgmental unit of the entire code. `}
def post_unit_obs (s : CodeState) (w : Code s)
  : CodeObsEq s
      (fib_postcompose (s .A) (s .B) (s .e) (s .Af) (s .Bf) (s .Bf) w
         (fib_id_compare (s .B) (s .Bf))) w
  ≔ [
| .right.p ↦ a ↦
    code_right_unit (s.1 .B) (y ↦ s.2 .B (s.0 .e .to a) y)
      (s.1 .e .to (s.2 .Af .trr a)) (s.2 .Bf .trr (s.0 .e .to a))
      (s.2 .e .to (s.2 .Af .liftr a)) (s.2 .Bf .liftr (s.0 .e .to a))
      (w.2 .trr a) (w.2 .liftr a)
| .left.p ↦ a ↦
    code_right_unit (s.0 .B) (y ↦ s.2 .B y (s.1 .e .to a))
      (s.0 .e .to (s.2 .Af .trl a)) (s.2 .Bf .trl (s.1 .e .to a))
      (s.2 .e .to (s.2 .Af .liftl a)) (s.2 .Bf .liftl (s.1 .e .to a))
      (w.2 .trl a) (w.2 .liftl a)
| .id.p ↦ b0 b1 ↦
    post_unit_obs (code_child_state s.0 s.1 s.2 b0 b1) (w.2 .id b0 b1)]

def pre_unit_obs (s : CodeState) (w : Code s)
  : CodeObsEq s
      (fib_precompose (s .A) (s .B) (s .e) (s .Af) (s .Af) (s .Bf)
         (fib_id_compare (s .A) (s .Af)) w) w
  ≔ [
| .right.p ↦ a ↦
    code_left_unit (s.1 .B) (y ↦ s.2 .B (s.0 .e .to a) y)
      (s.1 .e .to (s.2 .Af .trr a)) (s.2 .Bf .trr (s.0 .e .to a))
      (s.2 .e .to (s.2 .Af .liftr a)) (s.2 .Bf .liftr (s.0 .e .to a))
      (w.2 .trr a) (w.2 .liftr a)
| .left.p ↦ a ↦
    code_left_unit (s.0 .B) (y ↦ s.2 .B y (s.1 .e .to a))
      (s.0 .e .to (s.2 .Af .trl a)) (s.2 .Bf .trl (s.1 .e .to a))
      (s.2 .e .to (s.2 .Af .liftl a)) (s.2 .Bf .liftl (s.1 .e .to a))
      (w.2 .trl a) (w.2 .liftl a)
| .id.p ↦ b0 b1 ↦
    pre_unit_obs (code_child_state s.0 s.1 s.2 b0 b1) (w.2 .id b0 b1)]
