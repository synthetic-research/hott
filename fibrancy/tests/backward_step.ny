import "outer_fragment"
import "local"
import "contraction"
import "bridge_iso"
import "transfer"
import "back_transfer"
import "reverse_obs"
import "inverse"
import "direct_back"
import "generic_local"
import "uniform_local"
import "total_criterion"
import "total_assembly"
import "weak_local"
import "retract_total"
import "eta_assembly"

def BackState : Type ≔ sig (A : Type, B : Type, e : Eqv A B, Bf : isFibrant B)
def BackFibre (s : BackState) : Type ≔ Pair (isFibrant (s .A)) (a ↦ FibIso (s .A) (s .B) (s .e) a (s .Bf))
def BackRelativeState : Type ≔ sig (s0 : BackState, s1 : BackState, s2 : Br BackState s0 s1, z0 : BackFibre s0, z1 : BackFibre s1)
def BackRelative (r : BackRelativeState) : Type ≔ Br BackFibre (r .s2) (r .z0) (r .z1)

def backRight (r : BackRelativeState) : LocalSpec ≔
  let s0 ≔ r .s0 in let s1 ≔ r .s1 in let s2 ≔ r .s2 in
  reverseRightSpec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e) (s1 .e) (s2 .e) (s0 .Bf) (s1 .Bf) (s2 .Bf)
def backLeft (r : BackRelativeState) : LocalSpec ≔
  let s0 ≔ r .s0 in let s1 ≔ r .s1 in let s2 ≔ r .s2 in
  reverseLeftSpec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e) (s1 .e) (s2 .e) (s0 .Bf) (s1 .Bf) (s2 .Bf)

def BackAInput (r : BackRelativeState) : Type ≔ Pair (r .s0 .A) (a ↦ r .s1 .A)
def BackBInput (r : BackRelativeState) : Type ≔ Pair (r .s0 .B) (b ↦ r .s1 .B)
def backInputEqv (r : BackRelativeState) : Eqv (BackBInput r) (BackAInput r) ≔
  sigmaEqv (r .s0 .B) (r .s0 .A) (b ↦ r .s1 .B) (a ↦ r .s1 .A)
    (inverseEqv (r .s0 .A) (r .s0 .B) (r .s0 .e)) (b ↦ inverseEqv (r .s1 .A) (r .s1 .B) (r .s1 .e))

def backChild (r : BackRelativeState) (b : BackBInput r) : BackState ≔
  let s0 ≔ r .s0 in let s1 ≔ r .s1 in let s2 ≔ r .s2 in let b0 ≔ b .fst in let b1 ≔ b .snd in (
  A ≔ s2 .A (s0 .e .fro b0) (s1 .e .fro b1), B ≔ s2 .B b0 b1,
  e ≔ next (s0 .A) (s1 .A) (s2 .A) (s0 .B) (s1 .B) (s2 .B) (s0 .e) (s1 .e) (s2 .e) b0 b1,
  Bf ≔ s2 .Bf .id b0 b1)

def backChildObs (r : BackRelativeState) (a : BackAInput r) : Type ≔ isFibrant (r .s2 .A (a .fst) (a .snd))
def backChildCode (r : BackRelativeState) (b : BackBInput r) (o : backChildObs r (backInputEqv r .to b)) : Type ≔
  let s ≔ backChild r b in FibIso (s .A) (s .B) (s .e) o (s .Bf)

def BackChildSection (r : BackRelativeState) : Type ≔ sig (
  obs : (a : BackAInput r) → backChildObs r a,
  wit : (b : BackBInput r) → backChildCode r b (obs (backInputEqv r .to b)))

def backChildSpec (r : BackRelativeState) (c : (b : BackBInput r) → Total (BackFibre (backChild r b))) : WeakSpec ≔ (
  A ≔ BackBInput r, B ≔ BackAInput r, e ≔ backInputEqv r,
  O ≔ backChildObs r, Code ≔ backChildCode r, c ≔ c)

def childSectionEqv (r : BackRelativeState) (c : (b : BackBInput r) → Total (BackFibre (backChild r b)))
  : Eqv (WeakActual (backChildSpec r c)) (BackChildSection r) ≔ (
    to ≔ u ↦ (obs ≔ u .obs,wit ≔ u .wit), fro ≔ v ↦ (obs ≔ v .obs,wit ≔ v .wit),
    fro_to ≔ u ↦ rfl., to_fro ≔ v ↦ rfl., to_fro_to ≔ u ↦ rfl.)

def totalChildSection (r : BackRelativeState) (c : (b : BackBInput r) → Total (BackFibre (backChild r b))) : Total (BackChildSection r) ≔
  totalTransfer (WeakActual (backChildSpec r c)) (BackChildSection r) (childSectionEqv r c) (totalWeak (backChildSpec r c))

def BackStep (r : BackRelativeState) : Type ≔ sig (lr : Actual (backRight r), ll : Actual (backLeft r), child : BackChildSection r)

def encodeBack (r : BackRelativeState) (z : BackRelative r) : BackStep r ≔ (
  lr ≔ (obs ≔ a ↦ (z .fst .trr a,z .fst .liftr a), wit ≔ a ↦ (z .snd .trr a,z .snd .liftr a)),
  ll ≔ (obs ≔ a ↦ (z .fst .trl a,z .fst .liftl a), wit ≔ a ↦ (z .snd .trl a,z .snd .liftl a)),
  child ≔ (obs ≔ a ↦ z .fst .id (a .fst) (a .snd), wit ≔ b ↦ z .snd .id (b .fst) (b .snd)))

def backCanonical (r : BackRelativeState) : BackRelative r ≔
  let s0 ≔ r .s0 in let s1 ≔ r .s1 in let s2 ≔ r .s2 in let z0 ≔ r .z0 in let z1 ≔ r .z1 in
  (directBackward (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e) (s1 .e) (s2 .e) (z0 .fst) (z1 .fst) (s0 .Bf) (s1 .Bf) (s2 .Bf) (z0 .snd) (z1 .snd),
   directBackwardLift (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e) (s1 .e) (s2 .e) (z0 .fst) (z1 .fst) (s0 .Bf) (s1 .Bf) (s2 .Bf) (z0 .snd) (z1 .snd))

def decodeBackFst (r : BackRelativeState) (u : BackStep r) : Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst) ≔ [
| .trr.1 ↦ a ↦ u .lr .obs a .fst
| .trl.1 ↦ a ↦ u .ll .obs a .fst
| .liftr.1 ↦ a ↦ u .lr .obs a .snd
| .liftl.1 ↦ a ↦ u .ll .obs a .snd
| .id.1 ↦ a c ↦ u .child .obs (a,c)
| .trr.p ⤇ a ⤇ sym ((rel backCanonical r.2) .fst) .trr.1 a.2
| .trl.p ⤇ a ⤇ sym ((rel backCanonical r.2) .fst) .trl.1 a.2
| .liftr.p ⤇ a ⤇ sym ((rel backCanonical r.2) .fst) .liftr.1 a.2
| .liftl.p ⤇ a ⤇ sym ((rel backCanonical r.2) .fst) .liftl.1 a.2
| .id.p ⤇ a c ⤇ sym ((rel backCanonical r.2) .fst) .id.1 a.2 c.2]

def decodeBackSnd (r : BackRelativeState) (u : BackStep r) : Br FibIso (r .s2 .A) (r .s2 .B) (r .s2 .e) (decodeBackFst r u) (r .s2 .Bf) (r .z0 .snd) (r .z1 .snd) ≔ [
| .trr.1 ↦ a ↦ u .lr .wit a .fst
| .trl.1 ↦ a ↦ u .ll .wit a .fst
| .liftr.1 ↦ a ↦ u .lr .wit a .snd
| .liftl.1 ↦ a ↦ u .ll .wit a .snd
| .id.1 ↦ b c ↦ u .child .wit (b,c)
| .trr.p ⤇ a ⤇ sym ((rel backCanonical r.2) .snd) .trr.1 a.2
| .trl.p ⤇ a ⤇ sym ((rel backCanonical r.2) .snd) .trl.1 a.2
| .liftr.p ⤇ a ⤇ sym ((rel backCanonical r.2) .snd) .liftr.1 a.2
| .liftl.p ⤇ a ⤇ sym ((rel backCanonical r.2) .snd) .liftl.1 a.2
| .id.p ⤇ b c ⤇ sym ((rel backCanonical r.2) .snd) .id.1 b.2 c.2]

def decodeBack (r : BackRelativeState) (u : BackStep r) : BackRelative r ≔ (decodeBackFst r u,decodeBackSnd r u)
def backRound (r : BackRelativeState) (u : BackStep r) : eq (BackStep r) (encodeBack r (decodeBack r u)) u ≔ rfl.

def BackStepCode (r : BackRelativeState) : Type ≔ Pair (Actual (backRight r)) (x ↦ Pair (Actual (backLeft r)) (y ↦ BackChildSection r))
def backStepCodeEqv (r : BackRelativeState) : Eqv (BackStepCode r) (BackStep r) ≔ (
  to ≔ u ↦ (lr ≔ u .fst,ll ≔ u .snd .fst,child ≔ u .snd .snd),
  fro ≔ v ↦ (v .lr,(v .ll,v .child)),
  fro_to ≔ u ↦ rfl.,to_fro ≔ v ↦ rfl.,to_fro_to ≔ u ↦ rfl.)
def totalBackStep (r : BackRelativeState) (c : (b : BackBInput r) → Total (BackFibre (backChild r b))) : Total (BackStep r) ≔
  totalTransfer (BackStepCode r) (BackStep r) (backStepCodeEqv r)
    (totalSigma (Actual (backRight r)) (x ↦ Pair (Actual (backLeft r)) (y ↦ BackChildSection r))
      (totalActual (backRight r)) (x ↦ totalSigma (Actual (backLeft r)) (y ↦ BackChildSection r)
        (totalActual (backLeft r)) (y ↦ totalChildSection r c)))

def totalBackStepFromRelative (r : BackRelativeState) (t : Total (BackRelative r)) : Total (BackStep r) ≔
  totalRetract (BackRelative r) (BackStep r) (encodeBack r) (decodeBack r) (backRound r) t

def BackEta : Type ≔ (r : BackRelativeState) (z : BackRelative r) → eq (BackRelative r) (decodeBack r (encodeBack r z)) z

def totalBackRelative (r : BackRelativeState) (eta : BackEta) (c : (b : BackBInput r) → Total (BackFibre (backChild r b))) : Total (BackRelative r) ≔
  totalRetract (BackStep r) (BackRelative r) (decodeBack r) (encodeBack r) (eta r) (totalBackStep r c)

{` Conditional nested corecursion, with the same productivity caveat as the forward theorem. `}
def totalBackwardAssumingEta (eta : BackEta) (s : BackState) : Total (BackFibre s) ≔ [
| .centre ↦ (backTransfer (s .A) (s .B) (s .e) (s .Bf),backCompare (s .A) (s .B) (s .e) (s .Bf))
| .id.p ↦ z0 z1 ↦
    let r : BackRelativeState ≔ (s0 ≔ s.0,s1 ≔ s.1,s2 ≔ s.2,z0 ≔ z0,z1 ≔ z1) in
    totalBackRelative r eta.0 (b ↦ totalBackwardAssumingEta eta.0 (backChild r b))]

import "outer_criterion"
def fibTotal11AssumingEta (eta : FibreEta) (beta : BackEta) (A B : Type) (e : Eqv A B) : FibTotal11 A B e ≔ (
  cr ≔ Af ↦ totalForwardAssumingEta eta (A ≔ A,B ≔ B,e ≔ e,Af ≔ Af),
  cl ≔ Bf ↦ totalBackwardAssumingEta beta (A ≔ A,B ≔ B,e ≔ e,Bf ≔ Bf))
def fibBisimAssumingEta (eta : FibreEta) (beta : BackEta) (A B : Type) (e : Eqv A B)
  : isBisim (isFibrant A) (isFibrant B) (FibIso A B e) ≔ fibBisimFromTotal A B e (fibTotal11AssumingEta eta beta A B e)
