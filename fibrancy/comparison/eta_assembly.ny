import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "forward"
import "../boundary/hereditary_retract"

{` The proved retraction is in the direction from ForwardBoundaryFibre to
ForwardObservations. `}
def hereditary_forward_observations_from_fibre (r : ForwardBoundary)
  (t : Hereditary (ForwardBoundaryFibre r))
  : Hereditary (ForwardObservations r)
  ≔ hereditary_retract (ForwardBoundaryFibre r) (ForwardObservations r)
      (forward_observations r) (assemble_forward_observations r)
      (forward_observations_assemble r) t

{` The missing round trip is an explicit hypothesis, not an axiom. `}
def ForwardObservationEta : Type
  ≔ (r : ForwardBoundary) (z : ForwardBoundaryFibre r)
    → eq (ForwardBoundaryFibre r)
        (assemble_forward_observations r (forward_observations r z)) z

def hereditary_forward_fibre_from_observations (r : ForwardBoundary)
  (eta : ForwardObservationEta) (t : Hereditary (ForwardObservations r))
  : Hereditary (ForwardBoundaryFibre r)
  ≔ hereditary_retract (ForwardObservations r) (ForwardBoundaryFibre r)
      (assemble_forward_observations r) (forward_observations r) (eta r) t

def hereditary_forward_fibre_from_children (r : ForwardBoundary)
  (eta : ForwardObservationEta)
  (c : (b : ForwardChildInput r) → Hereditary (ForwardChildFamily r b))
  : Hereditary (ForwardBoundaryFibre r)
  ≔ hereditary_forward_fibre_from_observations r eta
      (hereditary_forward_observations r c)

{` Conditional nested corecursion.  The compiler does not verify productivity.
A stronger soundness/productivity argument is required before treating
this as a metatheoretic proof. `}
def hereditary_forward_from_observation_eta (eta : ForwardObservationEta)
  (s : ForwardState)
  : Hereditary (ForwardFibre s)
  ≔ [
| .centre ↦ (
    forward_transfer (s .A) (s .B) (s .e) (s .Af),
    forward_comparison (s .A) (s .B) (s .e) (s .Af))
| .id.p ↦ z0 z1 ↦
    let r : ForwardBoundary ≔ (
      s0 ≔ s.0,
      s1 ≔ s.1,
      s2 ≔ s.2,
      z0 ≔ z0,
      z1 ≔ z1) in
    hereditary_forward_fibre_from_children r eta.0
      (b ↦
       hereditary_forward_from_observation_eta eta.0 (forward_child r b))]
