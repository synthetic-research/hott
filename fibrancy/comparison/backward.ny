import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "backward_transfer"
import "backward_specs"
import "../foundations/inverse"
import "direct_backward"
import "../boundary/compatible_sections"
import "../boundary/hereditary_inhabitance"
import "hereditary_criterion"
import "../boundary/hereditary_assembly"
import "../boundary/weak_compatible_sections"
import "../boundary/hereditary_retract"
import "eta_assembly"

def BackState : Type ≔ sig (
  A : Type,
  B : Type,
  e : Eqv A B,
  Bf : isFibrant B )

def BackFibre (s : BackState) : Type
  ≔ Pair (isFibrant (s .A)) (a ↦ FibIso (s .A) (s .B) (s .e) a (s .Bf))

def BackRelativeState : Type ≔ sig (
  s0 : BackState,
  s1 : BackState,
  s2 : Br BackState s0 s1,
  z0 : BackFibre s0,
  z1 : BackFibre s1 )

def BackRelative (r : BackRelativeState) : Type
  ≔ Br BackFibre (r .s2) (r .z0) (r .z1)

def back_right (r : BackRelativeState) : LocalSpec ≔
  let s0 ≔ r .s0 in
  let s1 ≔ r .s1 in
  let s2 ≔ r .s2 in
  reverse_right_spec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B)
    (s0 .e) (s1 .e) (s2 .e) (s0 .Bf) (s1 .Bf) (s2 .Bf)

def back_left (r : BackRelativeState) : LocalSpec ≔
  let s0 ≔ r .s0 in
  let s1 ≔ r .s1 in
  let s2 ≔ r .s2 in
  reverse_left_spec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e)
    (s1 .e) (s2 .e) (s0 .Bf) (s1 .Bf) (s2 .Bf)

def BackAInput (r : BackRelativeState) : Type
  ≔ Pair (r .s0 .A) (a ↦ r .s1 .A)

def BackBInput (r : BackRelativeState) : Type
  ≔ Pair (r .s0 .B) (b ↦ r .s1 .B)

def back_input_eqv (r : BackRelativeState)
  : Eqv (BackBInput r) (BackAInput r)
  ≔ sigma_eqv (r .s0 .B) (r .s0 .A) (b ↦ r .s1 .B) (a ↦ r .s1 .A)
      (inverse_eqv (r .s0 .A) (r .s0 .B) (r .s0 .e))
      (b ↦ inverse_eqv (r .s1 .A) (r .s1 .B) (r .s1 .e))

def back_child (r : BackRelativeState) (b : BackBInput r) : BackState ≔
  let s0 ≔ r .s0 in
  let s1 ≔ r .s1 in
  let s2 ≔ r .s2 in
  let b0 ≔ b .fst in
  let b1 ≔ b .snd in
  (A ≔ s2 .A (s0 .e .fro b0) (s1 .e .fro b1),
   B ≔ s2 .B b0 b1,
   e ≔
     next (s0 .A) (s1 .A) (s2 .A) (s0 .B) (s1 .B) (s2 .B) (s0 .e) (s1 .e)
       (s2 .e) b0 b1,
   Bf ≔ s2 .Bf .id b0 b1)

def BackChildObs (r : BackRelativeState) (a : BackAInput r) : Type
  ≔ isFibrant (r .s2 .A (a .fst) (a .snd))

def BackChildCode (r : BackRelativeState) (b : BackBInput r)
  (o : BackChildObs r (back_input_eqv r .to b))
  : Type
  ≔
  let s ≔ back_child r b in
  FibIso (s .A) (s .B) (s .e) o (s .Bf)

def BackChildSection (r : BackRelativeState) : Type ≔ sig (
  obs : (a : BackAInput r) → BackChildObs r a,
  wit : (b : BackBInput r)
        → BackChildCode r b (obs (back_input_eqv r .to b)) )

def back_child_spec (r : BackRelativeState)
  (c : (b : BackBInput r) → Total (BackFibre (back_child r b)))
  : WeakSpec
  ≔ (
  A ≔ BackBInput r,
  B ≔ BackAInput r,
  e ≔ back_input_eqv r,
  O ≔ BackChildObs r,
  Code ≔ BackChildCode r,
  c ≔ c)

def child_section_eqv (r : BackRelativeState)
  (c : (b : BackBInput r) → Total (BackFibre (back_child r b)))
  : Eqv (WeakActual (back_child_spec r c)) (BackChildSection r)
  ≔ (
  to ≔ u ↦ (obs ≔ u .obs, wit ≔ u .wit),
  fro ≔ v ↦ (obs ≔ v .obs, wit ≔ v .wit),
  fro_to ≔ u ↦ rfl.,
  to_fro ≔ v ↦ rfl.,
  to_fro_to ≔ u ↦ rfl.)

def total_child_section (r : BackRelativeState)
  (c : (b : BackBInput r) → Total (BackFibre (back_child r b)))
  : Total (BackChildSection r)
  ≔ total_transfer (WeakActual (back_child_spec r c)) (BackChildSection r)
      (child_section_eqv r c) (total_weak (back_child_spec r c))

def BackStep (r : BackRelativeState) : Type ≔ sig (
  lr : Actual (back_right r),
  ll : Actual (back_left r),
  child : BackChildSection r )

def encode_back (r : BackRelativeState) (z : BackRelative r) : BackStep r
  ≔ (
  lr ≔ (
    obs ≔ a ↦ (z .fst .trr a, z .fst .liftr a),
    wit ≔ a ↦ (z .snd .trr a, z .snd .liftr a)),
  ll ≔ (
    obs ≔ a ↦ (z .fst .trl a, z .fst .liftl a),
    wit ≔ a ↦ (z .snd .trl a, z .snd .liftl a)),
  child ≔ (
    obs ≔ a ↦ z .fst .id (a .fst) (a .snd),
    wit ≔ b ↦ z .snd .id (b .fst) (b .snd)))

def back_canonical (r : BackRelativeState) : BackRelative r ≔
  let s0 ≔ r .s0 in
  let s1 ≔ r .s1 in
  let s2 ≔ r .s2 in
  let z0 ≔ r .z0 in
  let z1 ≔ r .z1 in
  (direct_backward (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e)
     (s1 .e) (s2 .e) (z0 .fst) (z1 .fst) (s0 .Bf) (s1 .Bf) (s2 .Bf)
     (z0 .snd) (z1 .snd),
   direct_backward_lift (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B)
     (s0 .e) (s1 .e) (s2 .e) (z0 .fst) (z1 .fst) (s0 .Bf) (s1 .Bf) (s2 .Bf)
     (z0 .snd) (z1 .snd))

def decode_back_fst (r : BackRelativeState) (u : BackStep r)
  : Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst)
  ≔ [
| .trr.1 ↦ a ↦ u .lr .obs a .fst
| .trl.1 ↦ a ↦ u .ll .obs a .fst
| .liftr.1 ↦ a ↦ u .lr .obs a .snd
| .liftl.1 ↦ a ↦ u .ll .obs a .snd
| .id.1 ↦ a c ↦ u .child .obs (a, c)
| .trr.p ⤇ a ⤇ sym ((rel back_canonical r.2) .fst) .trr.1 a.2
| .trl.p ⤇ a ⤇ sym ((rel back_canonical r.2) .fst) .trl.1 a.2
| .liftr.p ⤇ a ⤇ sym ((rel back_canonical r.2) .fst) .liftr.1 a.2
| .liftl.p ⤇ a ⤇ sym ((rel back_canonical r.2) .fst) .liftl.1 a.2
| .id.p ⤇ a c ⤇ sym ((rel back_canonical r.2) .fst) .id.1 a.2 c.2]

def decode_back_snd (r : BackRelativeState) (u : BackStep r)
  : Br FibIso (r .s2 .A) (r .s2 .B) (r .s2 .e) (decode_back_fst r u)
      (r .s2 .Bf) (r .z0 .snd) (r .z1 .snd)
  ≔ [
| .trr.1 ↦ a ↦ u .lr .wit a .fst
| .trl.1 ↦ a ↦ u .ll .wit a .fst
| .liftr.1 ↦ a ↦ u .lr .wit a .snd
| .liftl.1 ↦ a ↦ u .ll .wit a .snd
| .id.1 ↦ b c ↦ u .child .wit (b, c)
| .trr.p ⤇ a ⤇ sym ((rel back_canonical r.2) .snd) .trr.1 a.2
| .trl.p ⤇ a ⤇ sym ((rel back_canonical r.2) .snd) .trl.1 a.2
| .liftr.p ⤇ a ⤇ sym ((rel back_canonical r.2) .snd) .liftr.1 a.2
| .liftl.p ⤇ a ⤇ sym ((rel back_canonical r.2) .snd) .liftl.1 a.2
| .id.p ⤇ b c ⤇ sym ((rel back_canonical r.2) .snd) .id.1 b.2 c.2]

def decode_back (r : BackRelativeState) (u : BackStep r) : BackRelative r
  ≔ (decode_back_fst r u, decode_back_snd r u)

def back_round (r : BackRelativeState) (u : BackStep r)
  : eq (BackStep r) (encode_back r (decode_back r u)) u
  ≔ rfl.

def BackStepCode (r : BackRelativeState) : Type
  ≔ Pair (Actual (back_right r))
      (x ↦ Pair (Actual (back_left r)) (y ↦ BackChildSection r))

def back_step_code_eqv (r : BackRelativeState)
  : Eqv (BackStepCode r) (BackStep r)
  ≔ (
  to ≔ u ↦ (lr ≔ u .fst, ll ≔ u .snd .fst, child ≔ u .snd .snd),
  fro ≔ v ↦ (v .lr, (v .ll, v .child)),
  fro_to ≔ u ↦ rfl.,
  to_fro ≔ v ↦ rfl.,
  to_fro_to ≔ u ↦ rfl.)

def total_back_step (r : BackRelativeState)
  (c : (b : BackBInput r) → Total (BackFibre (back_child r b)))
  : Total (BackStep r)
  ≔ total_transfer (BackStepCode r) (BackStep r) (back_step_code_eqv r)
      (total_sigma (Actual (back_right r))
         (x ↦ Pair (Actual (back_left r)) (y ↦ BackChildSection r))
         (total_actual (back_right r))
         (x ↦
          total_sigma (Actual (back_left r)) (y ↦ BackChildSection r)
            (total_actual (back_left r)) (y ↦ total_child_section r c)))

def total_back_step_from_relative (r : BackRelativeState)
  (t : Total (BackRelative r))
  : Total (BackStep r)
  ≔ total_retract (BackRelative r) (BackStep r) (encode_back r)
      (decode_back r) (back_round r) t

def BackEta : Type
  ≔ (r : BackRelativeState) (z : BackRelative r)
    → eq (BackRelative r) (decode_back r (encode_back r z)) z

def total_back_relative (r : BackRelativeState) (eta : BackEta)
  (c : (b : BackBInput r) → Total (BackFibre (back_child r b)))
  : Total (BackRelative r)
  ≔ total_retract (BackStep r) (BackRelative r) (decode_back r)
      (encode_back r) (eta r) (total_back_step r c)

{` Conditional nested corecursion, with the same productivity caveat as the forward theorem. `}
def total_backward_assuming_eta (eta : BackEta) (s : BackState)
  : Total (BackFibre s)
  ≔ [
| .centre ↦ (
    back_transfer (s .A) (s .B) (s .e) (s .Bf),
    back_compare (s .A) (s .B) (s .e) (s .Bf))
| .id.p ↦ z0 z1 ↦
    let r : BackRelativeState ≔ (
      s0 ≔ s.0,
      s1 ≔ s.1,
      s2 ≔ s.2,
      z0 ≔ z0,
      z1 ≔ z1) in
    total_back_relative r eta.0
      (b ↦ total_backward_assuming_eta eta.0 (back_child r b))]

import "outer_criterion"

def fib_total11_assuming_eta (eta : FibreEta) (beta : BackEta) (A B : Type)
  (e : Eqv A B)
  : FibTotal11 A B e
  ≔ (
  cr ≔ Af ↦ total_forward_assuming_eta eta (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af),
  cl ≔ Bf ↦ total_backward_assuming_eta beta (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf))

def fib_bisim_assuming_eta (eta : FibreEta) (beta : BackEta) (A B : Type)
  (e : Eqv A B)
  : isBisim (isFibrant A) (isFibrant B) (FibIso A B e)
  ≔ fib_bisim_from_total A B e (fib_total11_assuming_eta eta beta A B e)
