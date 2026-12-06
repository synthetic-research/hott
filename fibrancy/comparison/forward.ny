import "../foundations/contraction"
import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "forward_specs"
import "../boundary/compatible_sections"
import "../boundary/hereditary_inhabitance"
import "hereditary_criterion"
import "../boundary/hereditary_assembly"
import "direct_forward"

def ForwardState : Type ≔ sig (
  A : Type,
  B : Type,
  e : Eqv A B,
  Af : isFibrant A )

def ForwardFibre (s : ForwardState) : Type
  ≔ Pair (isFibrant (s .B)) (FibIso (s .A) (s .B) (s .e) (s .Af))

def RelativeState : Type ≔ sig (
  s0 : ForwardState,
  s1 : ForwardState,
  s2 : Br ForwardState s0 s1,
  z0 : ForwardFibre s0,
  z1 : ForwardFibre s1 )

def RelativeFibre (r : RelativeState) : Type
  ≔ Br ForwardFibre (r .s2) (r .z0) (r .z1)

def spec_right (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  : LocalSpec
  ≔ right_spec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e)
      (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af)

def spec_left (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  : LocalSpec
  ≔ left_spec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e)
      (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af)

def actual_right (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  (z0 : ForwardFibre s0) (z1 : ForwardFibre s1)
  (z2 : Br ForwardFibre s2 z0 z1)
  : Actual (spec_right s0 s1 s2)
  ≔ (
  obs ≔ b ↦ (z2 .fst .trr b, z2 .fst .liftr b),
  wit ≔ a ↦ (z2 .snd .trr a, z2 .snd .liftr a))

def actual_left (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  (z0 : ForwardFibre s0) (z1 : ForwardFibre s1)
  (z2 : Br ForwardFibre s2 z0 z1)
  : Actual (spec_left s0 s1 s2)
  ≔ (
  obs ≔ b ↦ (z2 .fst .trl b, z2 .fst .liftl b),
  wit ≔ a ↦ (z2 .snd .trl a, z2 .snd .liftl a))

def long_right (r : RelativeState) : LocalSpec
  ≔ spec_right (r .s0) (r .s1) (r .s2)

def long_left (r : RelativeState) : LocalSpec
  ≔ spec_left (r .s0) (r .s1) (r .s2)

def child_state (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  (b0 : s0 .B) (b1 : s1 .B)
  : ForwardState
  ≔ (
  A ≔ s2 .A (s0 .e .fro b0) (s1 .e .fro b1),
  B ≔ s2 .B b0 b1,
  e ≔
    next (s0 .A) (s1 .A) (s2 .A) (s0 .B) (s1 .B) (s2 .B) (s0 .e) (s1 .e)
      (s2 .e) b0 b1,
  Af ≔ s2 .Af .id (s0 .e .fro b0) (s1 .e .fro b1))

def child_at (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  (z0 : ForwardFibre s0) (z1 : ForwardFibre s1)
  (z2 : Br ForwardFibre s2 z0 z1) (b0 : s0 .B) (b1 : s1 .B)
  : ForwardFibre (child_state s0 s1 s2 b0 b1)
  ≔ (z2 .fst .id b0 b1, z2 .snd .id b0 b1)

def long_child (r : RelativeState) (b : Pair (r .s0 .B) (b0 ↦ r .s1 .B))
  : ForwardState
  ≔ child_state (r .s0) (r .s1) (r .s2) (b .fst) (b .snd)

{` Only the five projectable longitudinal methods occur at dimension one.
Their higher actions are not extra ordinary projections. `}
def Step (r : RelativeState) : Type ≔ sig (
  lr : Actual (long_right r),
  ll : Actual (long_left r),
  li : (b : Pair (r .s0 .B) (b0 ↦ r .s1 .B))
       → ForwardFibre (long_child r b) )

def encode_step (r : RelativeState) (z : RelativeFibre r) : Step r ≔ (
  lr ≔ actual_right (r .s0) (r .s1) (r .s2) (r .z0) (r .z1) z,
  ll ≔ actual_left (r .s0) (r .s1) (r .s2) (r .z0) (r .z1) z,
  li ≔ b ↦
    child_at (r .s0) (r .s1) (r .s2) (r .z0) (r .z1) z (b .fst) (b .snd))

def canonical (r : RelativeState) : RelativeFibre r ≔
  let s0 ≔ r .s0 in
  let s1 ≔ r .s1 in
  let s2 ≔ r .s2 in
  let z0 ≔ r .z0 in
  let z1 ≔ r .z1 in
  (direct_forward (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e)
     (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af) (z0 .fst) (z1 .fst)
     (z0 .snd) (z1 .snd),
   direct_forward_lift (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B)
     (s0 .e) (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af) (z0 .fst) (z1 .fst)
     (z0 .snd) (z1 .snd))

def decode_fst (r : RelativeState) (u : Step r)
  : Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst)
  ≔ [
| .trr.1 ↦ b ↦ u .lr .obs b .fst
| .trl.1 ↦ b ↦ u .ll .obs b .fst
| .liftr.1 ↦ b ↦ u .lr .obs b .snd
| .liftl.1 ↦ b ↦ u .ll .obs b .snd
| .id.1 ↦ b c ↦ u .li (b, c) .fst
| .trr.p ⤇ b ⤇ sym ((rel canonical r.2) .fst) .trr.1 b.2
| .trl.p ⤇ b ⤇ sym ((rel canonical r.2) .fst) .trl.1 b.2
| .liftr.p ⤇ b ⤇ sym ((rel canonical r.2) .fst) .liftr.1 b.2
| .liftl.p ⤇ b ⤇ sym ((rel canonical r.2) .fst) .liftl.1 b.2
| .id.p ⤇ b c ⤇ sym ((rel canonical r.2) .fst) .id.1 b.2 c.2]

def decode_snd (r : RelativeState) (u : Step r)
  : Br FibIso (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af) (decode_fst r u)
      (r .z0 .snd) (r .z1 .snd)
  ≔ [
| .trr.1 ↦ a ↦ u .lr .wit a .fst
| .trl.1 ↦ a ↦ u .ll .wit a .fst
| .liftr.1 ↦ a ↦ u .lr .wit a .snd
| .liftl.1 ↦ a ↦ u .ll .wit a .snd
| .id.1 ↦ b c ↦ u .li (b, c) .snd
| .trr.p ⤇ a ⤇ sym ((rel canonical r.2) .snd) .trr.1 a.2
| .trl.p ⤇ a ⤇ sym ((rel canonical r.2) .snd) .trl.1 a.2
| .liftr.p ⤇ a ⤇ sym ((rel canonical r.2) .snd) .liftr.1 a.2
| .liftl.p ⤇ a ⤇ sym ((rel canonical r.2) .snd) .liftl.1 a.2
| .id.p ⤇ b c ⤇ sym ((rel canonical r.2) .snd) .id.1 b.2 c.2]

def decode_step (r : RelativeState) (u : Step r) : RelativeFibre r ≔ (
  decode_fst r u,
  decode_snd r u)

def step_round (r : RelativeState) (u : Step r)
  : eq (Step r) (encode_step r (decode_step r u)) u
  ≔ rfl.

{` The two nonrecursive packages are hereditarily inhabited.  The only
remaining input to this one-step assembly is Total of every child. `}
def ChildInput (r : RelativeState) : Type ≔ Pair (r .s0 .B) (b0 ↦ r .s1 .B)

def ChildFamily (r : RelativeState) (b : ChildInput r) : Type
  ≔ ForwardFibre (long_child r b)

def StepCode (r : RelativeState) : Type
  ≔ Pair (Actual (long_right r))
      (x ↦
       Pair (Actual (long_left r)) (y ↦ Pi (ChildInput r) (ChildFamily r)))

def step_code_eqv (r : RelativeState) : Eqv (StepCode r) (Step r) ≔ (
  to ≔ u ↦ (lr ≔ u .fst, ll ≔ u .snd .fst, li ≔ u .snd .snd),
  fro ≔ v ↦ (v .lr, (v .ll, v .li)),
  fro_to ≔ u ↦ rfl.,
  to_fro ≔ v ↦ rfl.,
  to_fro_to ≔ u ↦ rfl.)

def total_step (r : RelativeState)
  (c : (b : ChildInput r) → Total (ChildFamily r b))
  : Total (Step r)
  ≔ total_transfer (StepCode r) (Step r) (step_code_eqv r)
      (total_sigma (Actual (long_right r))
         (x ↦
          Pair (Actual (long_left r))
            (y ↦ Pi (ChildInput r) (ChildFamily r)))
         (total_actual (long_right r))
         (x ↦
          total_sigma (Actual (long_left r))
            (y ↦ Pi (ChildInput r) (ChildFamily r))
            (total_actual (long_left r))
            (y ↦ total_pi (ChildInput r) (ChildFamily r) c)))
