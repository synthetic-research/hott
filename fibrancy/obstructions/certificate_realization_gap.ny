import "../foundations/outer_fragment"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/compatible_sections"
import "../comparison/observation_families"
import "../comparison/guarded_clause_machine"
import "../comparison/symbolic_guarded_certificate"
import "root_eta"
import "bridge_selection_square"
import "trace_separation"

{` A family with genuine lower fillers but an unfillable
prescribed square. Its deliberately forgetful observations
nevertheless admit a total symbolic guarded certificate. `}
def SelectionCertificateInput
  (x : (CompleteFamily PointedBridgeSelectionFamily) .base)
  : Type
  ≔ Unit

def selection_certificate_child
  : FamMap
      (DecoratedFamily (CompleteFamily PointedBridgeSelectionFamily)
         SelectionCertificateInput) PointedBridgeSelectionFamily
  ≔ (base ≔ s ↦ SelUnit, fibre ≔ s z ↦ ())

def selection_certificate_local
  : FamMap (CompleteFamily PointedBridgeSelectionFamily)
      CompatibleSectionFamily
  ≔ (
  base ≔ s ↦ TrivialTraceSpec,
  fibre ≔ s z ↦ (obs ≔ b ↦ (), wit ≔ a ↦ ()))

def selection_symbolic_certificate
  : MachineCertificate PointedBridgeSelectionFamily
      SelectionCertificateInput selection_certificate_child
      selection_certificate_local selection_certificate_local
  ≔ total_machine_certificate PointedBridgeSelectionFamily
      SelectionCertificateInput selection_certificate_child
      selection_certificate_local selection_certificate_local

def no_selection_machine_realization
  (h : MachineRealization PointedBridgeSelectionFamily)
  : Empty
  ≔ no_dimension_two_fill
      (fillers_from_realization PointedBridgeSelectionFamily h
         (suc. (suc. zero.)))

{` A uniform algorithm cannot derive even the weak realization
from this certificate interface and depth-zero/one fillers.
This is not a counterexample to actual comparison filling. `}
def no_generic_certificate_realizer
  (h : (G : Family) (I : (CompleteFamily G) .base → Type)
       (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
       (l r : FamMap (CompleteFamily G) CompatibleSectionFamily) →
       MachineCertificate G I m l r → FillAt zero. G →
       FillAt (suc. zero.) G
       → MachineRealization G)
  : Empty
  ≔ no_selection_machine_realization
      (h PointedBridgeSelectionFamily SelectionCertificateInput
         selection_certificate_child selection_certificate_local
         selection_certificate_local selection_symbolic_certificate
         bridge_selection_fill0 bridge_selection_fill1)
