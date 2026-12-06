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

def BackwardState : Type ≔ sig (
  A : Type,
  B : Type,
  e : Eqv A B,
  Bf : isFibrant B )

def BackwardFibre (s : BackwardState) : Type
  ≔ Pair (isFibrant (s .A))
      (a ↦ FibrancyComparison (s .A) (s .B) (s .e) a (s .Bf))

def BackwardBoundary : Type ≔ sig (
  s0 : BackwardState,
  s1 : BackwardState,
  s2 : Br BackwardState s0 s1,
  z0 : BackwardFibre s0,
  z1 : BackwardFibre s1 )

def BackwardBoundaryFibre (r : BackwardBoundary) : Type
  ≔ Br BackwardFibre (r .s2) (r .z0) (r .z1)

def backward_right (r : BackwardBoundary) : SectionSpec ≔
  let s0 ≔ r .s0 in
  let s1 ≔ r .s1 in
  let s2 ≔ r .s2 in
  backward_right_spec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B)
    (s0 .e) (s1 .e) (s2 .e) (s0 .Bf) (s1 .Bf) (s2 .Bf)

def backward_left (r : BackwardBoundary) : SectionSpec ≔
  let s0 ≔ r .s0 in
  let s1 ≔ r .s1 in
  let s2 ≔ r .s2 in
  backward_left_spec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B)
    (s0 .e) (s1 .e) (s2 .e) (s0 .Bf) (s1 .Bf) (s2 .Bf)

def BackwardAInput (r : BackwardBoundary) : Type
  ≔ Pair (r .s0 .A) (a ↦ r .s1 .A)

def BackwardBInput (r : BackwardBoundary) : Type
  ≔ Pair (r .s0 .B) (b ↦ r .s1 .B)

def backward_input_eqv (r : BackwardBoundary)
  : Eqv (BackwardBInput r) (BackwardAInput r)
  ≔ sigma_eqv (r .s0 .B) (r .s0 .A) (b ↦ r .s1 .B) (a ↦ r .s1 .A)
      (inverse_eqv (r .s0 .A) (r .s0 .B) (r .s0 .e))
      (b ↦ inverse_eqv (r .s1 .A) (r .s1 .B) (r .s1 .e))

def backward_child (r : BackwardBoundary) (b : BackwardBInput r)
  : BackwardState
  ≔
  let s0 ≔ r .s0 in
  let s1 ≔ r .s1 in
  let s2 ≔ r .s2 in
  let b0 ≔ b .fst in
  let b1 ≔ b .snd in
  (A ≔ s2 .A (s0 .e .fro b0) (s1 .e .fro b1),
   B ≔ s2 .B b0 b1,
   e ≔
     bridge_equiv (s0 .A) (s1 .A) (s2 .A) (s0 .B) (s1 .B) (s2 .B) (s0 .e)
       (s1 .e) (s2 .e) b0 b1,
   Bf ≔ s2 .Bf .id b0 b1)

def BackwardChildObs (r : BackwardBoundary) (a : BackwardAInput r) : Type
  ≔ isFibrant (r .s2 .A (a .fst) (a .snd))

def BackwardChildComparison (r : BackwardBoundary) (b : BackwardBInput r)
  (o : BackwardChildObs r (backward_input_eqv r .to b))
  : Type
  ≔
  let s ≔ backward_child r b in
  FibrancyComparison (s .A) (s .B) (s .e) o (s .Bf)

def BackwardChildSection (r : BackwardBoundary) : Type ≔ sig (
  obs : (a : BackwardAInput r) → BackwardChildObs r a,
  wit : (b : BackwardBInput r)
        → BackwardChildComparison r b (obs (backward_input_eqv r .to b)) )

def backward_child_spec (r : BackwardBoundary)
  (c : (b : BackwardBInput r)
       → Hereditary (BackwardFibre (backward_child r b)))
  : WeakSectionSpec
  ≔ (
  A ≔ BackwardBInput r,
  B ≔ BackwardAInput r,
  e ≔ backward_input_eqv r,
  O ≔ BackwardChildObs r,
  Code ≔ BackwardChildComparison r,
  c ≔ c)

def child_section_eqv (r : BackwardBoundary)
  (c : (b : BackwardBInput r)
       → Hereditary (BackwardFibre (backward_child r b)))
  : Eqv (WeakCompatibleSection (backward_child_spec r c))
      (BackwardChildSection r)
  ≔ (
  to ≔ u ↦ (obs ≔ u .obs, wit ≔ u .wit),
  fro ≔ v ↦ (obs ≔ v .obs, wit ≔ v .wit),
  fro_to ≔ u ↦ rfl.,
  to_fro ≔ v ↦ rfl.,
  to_fro_to ≔ u ↦ rfl.)

def hereditary_backward_child_section (r : BackwardBoundary)
  (c : (b : BackwardBInput r)
       → Hereditary (BackwardFibre (backward_child r b)))
  : Hereditary (BackwardChildSection r)
  ≔ hereditary_transfer (WeakCompatibleSection (backward_child_spec r c))
      (BackwardChildSection r) (child_section_eqv r c)
      (hereditary_weak_compatible_section (backward_child_spec r c))

def BackwardObservations (r : BackwardBoundary) : Type ≔ sig (
  right : CompatibleSection (backward_right r),
  left : CompatibleSection (backward_left r),
  children : BackwardChildSection r )

def backward_observations (r : BackwardBoundary)
  (z : BackwardBoundaryFibre r)
  : BackwardObservations r
  ≔ (
  right ≔ (
    obs ≔ a ↦ (z .fst .trr a, z .fst .liftr a),
    wit ≔ a ↦ (z .snd .trr a, z .snd .liftr a)),
  left ≔ (
    obs ≔ a ↦ (z .fst .trl a, z .fst .liftl a),
    wit ≔ a ↦ (z .snd .trl a, z .snd .liftl a)),
  children ≔ (
    obs ≔ a ↦ z .fst .id (a .fst) (a .snd),
    wit ≔ b ↦ z .snd .id (b .fst) (b .snd)))

def fill_backward_boundary (r : BackwardBoundary) : BackwardBoundaryFibre r
  ≔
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

def assemble_backward_observations_fst (r : BackwardBoundary)
  (u : BackwardObservations r)
  : Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst)
  ≔ [
| .trr.1 ↦ a ↦ u .right .obs a .fst
| .trl.1 ↦ a ↦ u .left .obs a .fst
| .liftr.1 ↦ a ↦ u .right .obs a .snd
| .liftl.1 ↦ a ↦ u .left .obs a .snd
| .id.1 ↦ a c ↦ u .children .obs (a, c)
| .trr.p ⤇ a ⤇ sym ((rel fill_backward_boundary r.2) .fst) .trr.1 a.2
| .trl.p ⤇ a ⤇ sym ((rel fill_backward_boundary r.2) .fst) .trl.1 a.2
| .liftr.p ⤇ a ⤇ sym ((rel fill_backward_boundary r.2) .fst) .liftr.1 a.2
| .liftl.p ⤇ a ⤇ sym ((rel fill_backward_boundary r.2) .fst) .liftl.1 a.2
| .id.p ⤇ a c ⤇ sym ((rel fill_backward_boundary r.2) .fst) .id.1 a.2 c.2]

def assemble_backward_observations_snd (r : BackwardBoundary)
  (u : BackwardObservations r)
  : Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e)
      (assemble_backward_observations_fst r u) (r .s2 .Bf) (r .z0 .snd)
      (r .z1 .snd)
  ≔ [
| .trr.1 ↦ a ↦ u .right .wit a .fst
| .trl.1 ↦ a ↦ u .left .wit a .fst
| .liftr.1 ↦ a ↦ u .right .wit a .snd
| .liftl.1 ↦ a ↦ u .left .wit a .snd
| .id.1 ↦ b c ↦ u .children .wit (b, c)
| .trr.p ⤇ a ⤇ sym ((rel fill_backward_boundary r.2) .snd) .trr.1 a.2
| .trl.p ⤇ a ⤇ sym ((rel fill_backward_boundary r.2) .snd) .trl.1 a.2
| .liftr.p ⤇ a ⤇ sym ((rel fill_backward_boundary r.2) .snd) .liftr.1 a.2
| .liftl.p ⤇ a ⤇ sym ((rel fill_backward_boundary r.2) .snd) .liftl.1 a.2
| .id.p ⤇ b c ⤇ sym ((rel fill_backward_boundary r.2) .snd) .id.1 b.2 c.2]

def assemble_backward_observations (r : BackwardBoundary)
  (u : BackwardObservations r)
  : BackwardBoundaryFibre r
  ≔ (
  assemble_backward_observations_fst r u,
  assemble_backward_observations_snd r u)

def backward_observations_assemble (r : BackwardBoundary)
  (u : BackwardObservations r)
  : eq (BackwardObservations r)
      (backward_observations r (assemble_backward_observations r u)) u
  ≔ rfl.

def BackwardObservationProduct (r : BackwardBoundary) : Type
  ≔ Pair (CompatibleSection (backward_right r))
      (x ↦
       Pair (CompatibleSection (backward_left r))
         (y ↦ BackwardChildSection r))

def backward_observation_product_eqv (r : BackwardBoundary)
  : Eqv (BackwardObservationProduct r) (BackwardObservations r)
  ≔ (
  to ≔ u ↦ (right ≔ u .fst, left ≔ u .snd .fst, children ≔ u .snd .snd),
  fro ≔ v ↦ (v .right, (v .left, v .children)),
  fro_to ≔ u ↦ rfl.,
  to_fro ≔ v ↦ rfl.,
  to_fro_to ≔ u ↦ rfl.)

def hereditary_backward_observations (r : BackwardBoundary)
  (c : (b : BackwardBInput r)
       → Hereditary (BackwardFibre (backward_child r b)))
  : Hereditary (BackwardObservations r)
  ≔ hereditary_transfer (BackwardObservationProduct r)
      (BackwardObservations r) (backward_observation_product_eqv r)
      (hereditary_sigma (CompatibleSection (backward_right r))
         (x ↦
          Pair (CompatibleSection (backward_left r))
            (y ↦ BackwardChildSection r))
         (hereditary_compatible_section (backward_right r))
         (x ↦
          hereditary_sigma (CompatibleSection (backward_left r))
            (y ↦ BackwardChildSection r)
            (hereditary_compatible_section (backward_left r))
            (y ↦ hereditary_backward_child_section r c)))

def hereditary_backward_observations_from_fibre (r : BackwardBoundary)
  (t : Hereditary (BackwardBoundaryFibre r))
  : Hereditary (BackwardObservations r)
  ≔ hereditary_retract (BackwardBoundaryFibre r) (BackwardObservations r)
      (backward_observations r) (assemble_backward_observations r)
      (backward_observations_assemble r) t

def BackwardObservationEta : Type
  ≔ (r : BackwardBoundary) (z : BackwardBoundaryFibre r)
    → eq (BackwardBoundaryFibre r)
        (assemble_backward_observations r (backward_observations r z)) z

def hereditary_backward_fibre (r : BackwardBoundary)
  (eta : BackwardObservationEta)
  (c : (b : BackwardBInput r)
       → Hereditary (BackwardFibre (backward_child r b)))
  : Hereditary (BackwardBoundaryFibre r)
  ≔ hereditary_retract (BackwardObservations r) (BackwardBoundaryFibre r)
      (assemble_backward_observations r) (backward_observations r) (eta r)
      (hereditary_backward_observations r c)

{` Conditional nested corecursion, with the same productivity caveat as the forward theorem. `}
def hereditary_backward_from_observation_eta (eta : BackwardObservationEta)
  (s : BackwardState)
  : Hereditary (BackwardFibre s)
  ≔ [
| .centre ↦ (
    backward_transfer (s .A) (s .B) (s .e) (s .Bf),
    backward_comparison (s .A) (s .B) (s .e) (s .Bf))
| .id.p ↦ z0 z1 ↦
    let r : BackwardBoundary ≔ (
      s0 ≔ s.0,
      s1 ≔ s.1,
      s2 ≔ s.2,
      z0 ≔ z0,
      z1 ≔ z1) in
    hereditary_backward_fibre r eta.0
      (b ↦
       hereditary_backward_from_observation_eta eta.0 (backward_child r b))]

import "outer_criterion"

def comparison_hereditary11_from_observation_eta
  (eta : ForwardObservationEta) (beta : BackwardObservationEta)
  (A B : Type) (e : Eqv A B)
  : ComparisonHereditary11 A B e
  ≔ (
  cr ≔ Af ↦
    hereditary_forward_from_observation_eta eta
      (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af),
  cl ≔ Bf ↦
    hereditary_backward_from_observation_eta beta
      (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf))

def comparison_bisim_from_observation_eta (eta : ForwardObservationEta)
  (beta : BackwardObservationEta) (A B : Type) (e : Eqv A B)
  : isBisim (isFibrant A) (isFibrant B) (FibrancyComparison A B e)
  ≔ comparison_bisim_from_hereditary11 A B e
      (comparison_hereditary11_from_observation_eta eta beta A B e)
