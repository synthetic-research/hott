import "contraction"
import "outer_fragment"
import "local"
import "bridge_iso"
import "transfer"
import "long_spec"
import "generic_local"
import "uniform_local"
import "total_criterion"
import "total_assembly"
import "direct_bridge"

def ForwardState : Type ≔ sig (A : Type, B : Type, e : Eqv A B, Af : isFibrant A)
def ForwardFibre (s : ForwardState) : Type ≔ Pair (isFibrant (s .B)) (FibIso (s .A) (s .B) (s .e) (s .Af))

def RelativeState : Type ≔ sig (
  s0 : ForwardState, s1 : ForwardState, s2 : Br ForwardState s0 s1,
  z0 : ForwardFibre s0, z1 : ForwardFibre s1)

def RelativeFibre (r : RelativeState) : Type ≔ Br ForwardFibre (r .s2) (r .z0) (r .z1)

def specRight (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1) : LocalSpec ≔
  rightSpec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e) (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af)
def specLeft (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1) : LocalSpec ≔
  leftSpec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e) (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af)

def actualRight (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1) (z0 : ForwardFibre s0) (z1 : ForwardFibre s1)
  (z2 : Br ForwardFibre s2 z0 z1) : Actual (specRight s0 s1 s2) ≔ (
    obs ≔ b ↦ (z2 .fst .trr b,z2 .fst .liftr b), wit ≔ a ↦ (z2 .snd .trr a,z2 .snd .liftr a))
def actualLeft (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1) (z0 : ForwardFibre s0) (z1 : ForwardFibre s1)
  (z2 : Br ForwardFibre s2 z0 z1) : Actual (specLeft s0 s1 s2) ≔ (
    obs ≔ b ↦ (z2 .fst .trl b,z2 .fst .liftl b), wit ≔ a ↦ (z2 .snd .trl a,z2 .snd .liftl a))

def longRight (r : RelativeState) : LocalSpec ≔ specRight (r .s0) (r .s1) (r .s2)
def longLeft (r : RelativeState) : LocalSpec ≔ specLeft (r .s0) (r .s1) (r .s2)

def childState (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1) (b0 : s0 .B) (b1 : s1 .B) : ForwardState ≔ (
  A ≔ s2 .A (s0 .e .fro b0) (s1 .e .fro b1), B ≔ s2 .B b0 b1,
  e ≔ next (s0 .A) (s1 .A) (s2 .A) (s0 .B) (s1 .B) (s2 .B) (s0 .e) (s1 .e) (s2 .e) b0 b1,
  Af ≔ s2 .Af .id (s0 .e .fro b0) (s1 .e .fro b1))

def childAt (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1) (z0 : ForwardFibre s0) (z1 : ForwardFibre s1)
  (z2 : Br ForwardFibre s2 z0 z1) (b0 : s0 .B) (b1 : s1 .B) : ForwardFibre (childState s0 s1 s2 b0 b1) ≔ (
    z2 .fst .id b0 b1, z2 .snd .id b0 b1)

def longChild (r : RelativeState) (b : Pair (r .s0 .B) (b0 ↦ r .s1 .B)) : ForwardState ≔
  childState (r .s0) (r .s1) (r .s2) (b .fst) (b .snd)

{` Only the five projectable longitudinal methods occur at dimension one.
   Their higher actions are not extra ordinary projections. `}
def Step (r : RelativeState) : Type ≔ sig (
  lr : Actual (longRight r), ll : Actual (longLeft r),
  li : (b : Pair (r .s0 .B) (b0 ↦ r .s1 .B)) → ForwardFibre (longChild r b))

def encodeStep (r : RelativeState) (z : RelativeFibre r) : Step r ≔ (
  lr ≔ actualRight (r .s0) (r .s1) (r .s2) (r .z0) (r .z1) z,
  ll ≔ actualLeft (r .s0) (r .s1) (r .s2) (r .z0) (r .z1) z,
  li ≔ b ↦ childAt (r .s0) (r .s1) (r .s2) (r .z0) (r .z1) z (b .fst) (b .snd))

def canonical (r : RelativeState) : RelativeFibre r ≔
  let s0 ≔ r .s0 in let s1 ≔ r .s1 in let s2 ≔ r .s2 in let z0 ≔ r .z0 in let z1 ≔ r .z1 in
  (directForward (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e) (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af) (z0 .fst) (z1 .fst) (z0 .snd) (z1 .snd),
   directForwardLift (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e) (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af) (z0 .fst) (z1 .fst) (z0 .snd) (z1 .snd))

def decodeFst (r : RelativeState) (u : Step r) : Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst) ≔ [
| .trr.1 ↦ b ↦ u .lr .obs b .fst
| .trl.1 ↦ b ↦ u .ll .obs b .fst
| .liftr.1 ↦ b ↦ u .lr .obs b .snd
| .liftl.1 ↦ b ↦ u .ll .obs b .snd
| .id.1 ↦ b c ↦ u .li (b,c) .fst
| .trr.p ⤇ b ⤇ sym ((rel canonical r.2) .fst) .trr.1 b.2
| .trl.p ⤇ b ⤇ sym ((rel canonical r.2) .fst) .trl.1 b.2
| .liftr.p ⤇ b ⤇ sym ((rel canonical r.2) .fst) .liftr.1 b.2
| .liftl.p ⤇ b ⤇ sym ((rel canonical r.2) .fst) .liftl.1 b.2
| .id.p ⤇ b c ⤇ sym ((rel canonical r.2) .fst) .id.1 b.2 c.2
]

def decodeSnd (r : RelativeState) (u : Step r) : Br FibIso (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af) (decodeFst r u) (r .z0 .snd) (r .z1 .snd) ≔ [
| .trr.1 ↦ a ↦ u .lr .wit a .fst
| .trl.1 ↦ a ↦ u .ll .wit a .fst
| .liftr.1 ↦ a ↦ u .lr .wit a .snd
| .liftl.1 ↦ a ↦ u .ll .wit a .snd
| .id.1 ↦ b c ↦ u .li (b,c) .snd
| .trr.p ⤇ a ⤇ sym ((rel canonical r.2) .snd) .trr.1 a.2
| .trl.p ⤇ a ⤇ sym ((rel canonical r.2) .snd) .trl.1 a.2
| .liftr.p ⤇ a ⤇ sym ((rel canonical r.2) .snd) .liftr.1 a.2
| .liftl.p ⤇ a ⤇ sym ((rel canonical r.2) .snd) .liftl.1 a.2
| .id.p ⤇ b c ⤇ sym ((rel canonical r.2) .snd) .id.1 b.2 c.2
]

def decodeStep (r : RelativeState) (u : Step r) : RelativeFibre r ≔ (decodeFst r u,decodeSnd r u)

def stepRound (r : RelativeState) (u : Step r) : eq (Step r) (encodeStep r (decodeStep r u)) u ≔ rfl.

{` The two nonrecursive packages are hereditarily inhabited.  The only
   remaining input to this one-step assembly is Total of every child. `}
def ChildInput (r : RelativeState) : Type ≔ Pair (r .s0 .B) (b0 ↦ r .s1 .B)
def ChildFamily (r : RelativeState) (b : ChildInput r) : Type ≔ ForwardFibre (longChild r b)
def StepCode (r : RelativeState) : Type ≔ Pair (Actual (longRight r)) (x ↦ Pair (Actual (longLeft r)) (y ↦ Pi (ChildInput r) (ChildFamily r)))
def stepCodeEqv (r : RelativeState) : Eqv (StepCode r) (Step r) ≔ (
  to ≔ u ↦ (lr ≔ u .fst, ll ≔ u .snd .fst, li ≔ u .snd .snd),
  fro ≔ v ↦ (v .lr,(v .ll,v .li)),
  fro_to ≔ u ↦ rfl., to_fro ≔ v ↦ rfl., to_fro_to ≔ u ↦ rfl.)

def totalStep (r : RelativeState) (c : (b : ChildInput r) → Total (ChildFamily r b)) : Total (Step r) ≔
  totalTransfer (StepCode r) (Step r) (stepCodeEqv r)
    (totalSigma (Actual (longRight r)) (x ↦ Pair (Actual (longLeft r)) (y ↦ Pi (ChildInput r) (ChildFamily r)))
      (totalActual (longRight r))
      (x ↦ totalSigma (Actual (longLeft r)) (y ↦ Pi (ChildInput r) (ChildFamily r))
        (totalActual (longLeft r)) (y ↦ totalPi (ChildInput r) (ChildFamily r) c)))
