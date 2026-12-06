import "../boundary/boundary_tower"
import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../boundary/uniform_selection"
import "../boundary/fixed_endpoint_transport"
import "../comparison/tower_lifts"
import "root_eta"

def TransportLiftStructure (A : Type) : Type ≔ codata [
| x .trr.p : A.0 → A.1
| x .trl.p : A.1 → A.0
| x .liftr.p : (a : A.0) → A.2 a (x.2 .trr a)
| x .liftl.p : (b : A.1) → A.2 (x.2 .trl b) b ]

def unit_transport_lift : TransportLiftStructure Unit ≔ [
| .trr.p ↦ a ↦ ()
| .trl.p ↦ a ↦ ()
| .liftr.p ↦ a ↦ ()
| .liftl.p ↦ a ↦ ()]

def DRel : Br Type Unit Unit ≔ Gel Unit Unit (a b ↦ Dim)

def drel_transport_lift
  : Br TransportLiftStructure DRel unit_transport_lift unit_transport_lift
  ≔ [
| .trr.1 ↦ a ↦ ()
| .trl.1 ↦ a ↦ ()
| .liftr.1 ↦ a ↦ (ungel ≔ zero.)
| .liftl.1 ↦ a ↦ (ungel ≔ zero.)
| .trr.p ⤇ a ⤇ a.2
| .trl.p ⤇ a ⤇ a.2
| .liftr.p ⤇ a ⤇ sym (rel (a.2))
| .liftl.p ⤇ a ⤇ sym (rel (a.2))]

def EitherZero (p v : Dim) : Type ≔ match p [
| zero. ↦ Unit
| suc. k ↦ match v [ zero. ↦ Unit | suc. l ↦ Empty ]]

def either_zero_right (p : Dim) : EitherZero p zero. ≔ match p [
| zero. ↦ ()
| suc. k ↦ ()]

def DSquare : Type⁽ᵖᵖ⁾ DRel DRel DRel (rel Unit) ≔ sig (
  x .ok : EitherZero (x.20 .ungel) (x.12 .ungel) )

def dsquare_transport_lift
  : TransportLiftStructure⁽ᵖᵖ⁾ DSquare drel_transport_lift
      drel_transport_lift drel_transport_lift (rel unit_transport_lift)
  ≔ [
| .trr.1 ↦ a ⤇ a.2
| .trl.1 ↦ a ⤇ a.2
| .liftr.1 ↦ a ⤇ (ok ≔ ())
| .liftl.1 ↦ a ⤇ (ok ≔ ())
| .trr.2 ↦ a ⤇ ()
| .trl.2 ↦ a ⤇ (ungel ≔ zero.)
| .liftr.2 ↦ a ⤇ sym (ok ≔ either_zero_right (a.2 .ungel))
| .liftl.2 ↦ a ⤇ sym (ok ≔ ())
| .trr.p ⤇ a ⤇ a.22
| .trl.p ⤇ a ⤇ a.22
| .liftr.p ⤇ a ⤇ a.22⁽ᵖ¹²⁾
| .liftl.p ⤇ a ⤇ a.22⁽ᵖ¹²⁾]

def TransportLiftState : Type ≔ sig (
  A : Type,
  f : TransportLiftStructure A )

def TransportLiftFamily : Family ≔ (
  base ≔ TransportLiftState,
  fibre ≔ s ↦ s .A)

def transport_lift_family_lifts
  : LiftOps (TransportLiftFamily .base) (TransportLiftFamily .fibre)
  ≔ (
  right ≔ s0 s1 s2 a ↦ (s2 .f .trr a, s2 .f .liftr a),
  left ≔ s0 s1 s2 b ↦ (s2 .f .trl b, s2 .f .liftl b))

def UnitState : TransportLiftState ≔ (A ≔ Unit, f ≔ unit_transport_lift)

def DRelState : Br TransportLiftState UnitState UnitState ≔ (
  A ≔ DRel,
  f ≔ drel_transport_lift)

def DSquareState
  : TransportLiftState⁽ᵖᵖ⁾ DRelState DRelState DRelState (rel UnitState)
  ≔ (A ≔ DSquare, f ≔ dsquare_transport_lift)

def rb : FixedTargetBoundary TransportLiftFamily UnitState () ≔ (
  source ≔ UnitState,
  edge ≔ DRelState,
  value ≔ ())

def rb_bridge
  : Br (FixedTargetBoundary TransportLiftFamily UnitState ()) rb rb
  ≔ (
  source ≔ DRelState,
  edge ≔ sym DSquareState,
  value ≔ (ungel ≔ suc. zero.))

def rb_witness
  : (FixedTargetFamily TransportLiftFamily UnitState ()) .fibre rb
  ≔ (ungel ≔ suc. zero.)

def no_fixed_endpoint_lift (h : FixedEndpointLift TransportLiftFamily)
  : Empty
  ≔
  let w ≔ h .right UnitState () rb rb rb_bridge rb_witness in
  (sym (w .snd)) .ok

{` Stronger example: the prescribed opposite value has no relative
witness at the source at all. Both axes still have the weak lifts. `}
def dim_transport_lift : TransportLiftStructure Dim ≔ [
| .trr.p ↦ a ↦ a
| .trl.p ↦ a ↦ a
| .liftr.p ↦ a ↦ rel a
| .liftl.p ↦ a ↦ rel a]

def Star (a b : Dim) : Type ≔ match a [
| zero. ↦ Unit
| suc. k ↦ match b [ zero. ↦ Unit | suc. l ↦ Empty ]]

def star_zero_right (a : Dim) : Star a zero. ≔ match a [
| zero. ↦ ()
| suc. k ↦ ()]

def StarRel : Br Type Dim Dim ≔ Gel Dim Dim Star

def star_transport_lift
  : Br TransportLiftStructure StarRel dim_transport_lift dim_transport_lift
  ≔ [
| .trr.1 ↦ a ↦ zero.
| .trl.1 ↦ a ↦ zero.
| .liftr.1 ↦ a ↦ (ungel ≔ star_zero_right a)
| .liftl.1 ↦ a ↦ (ungel ≔ ())
| .trr.p ⤇ a ⤇ a.2
| .trl.p ⤇ a ⤇ a.2
| .liftr.p ⤇ a ⤇ sym (rel (a.2))
| .liftl.p ⤇ a ⤇ sym (rel (a.2))]

def AllRel : Br Type Dim Dim ≔ Gel Dim Dim (a b ↦ Unit)

def all_transport_lift
  : Br TransportLiftStructure AllRel dim_transport_lift dim_transport_lift
  ≔ [
| .trr.1 ↦ a ↦ zero.
| .trl.1 ↦ a ↦ zero.
| .liftr.1 ↦ a ↦ (ungel ≔ ())
| .liftl.1 ↦ a ↦ (ungel ≔ ())
| .trr.p ⤇ a ⤇ a.2
| .trl.p ⤇ a ⤇ a.2
| .liftr.p ⤇ a ⤇ sym (rel (a.2))
| .liftl.p ⤇ a ⤇ sym (rel (a.2))]

def StarSquare : Type⁽ᵖᵖ⁾ StarRel StarRel AllRel (rel Dim) ≔ sig (
  x .ok : Unit )

def star_square_transport_lift
  : TransportLiftStructure⁽ᵖᵖ⁾ StarSquare star_transport_lift
      star_transport_lift all_transport_lift (rel dim_transport_lift)
  ≔ [
| .trr.1 ↦ a ⤇ (ungel ≔ ())
| .trl.1 ↦ a ⤇ (ungel ≔ ())
| .liftr.1 ↦ a ⤇ (ok ≔ ())
| .liftl.1 ↦ a ⤇ (ok ≔ ())
| .trr.2 ↦ a ⤇ zero.
| .trl.2 ↦ a ⤇ (ungel ≔ ())
| .liftr.2 ↦ a ⤇ sym (ok ≔ ())
| .liftl.2 ↦ a ⤇ sym (ok ≔ ())
| .trr.p ⤇ a ⤇ a.22
| .trl.p ⤇ a ⤇ a.22
| .liftr.p ⤇ a ⤇ a.22⁽ᵖ¹²⁾
| .liftl.p ⤇ a ⤇ a.22⁽ᵖ¹²⁾]

def DimState : TransportLiftState ≔ (A ≔ Dim, f ≔ dim_transport_lift)

def StarRelState : Br TransportLiftState DimState DimState ≔ (
  A ≔ StarRel,
  f ≔ star_transport_lift)

def AllRelState : Br TransportLiftState DimState DimState ≔ (
  A ≔ AllRel,
  f ≔ all_transport_lift)

def StarSquareState
  : TransportLiftState⁽ᵖᵖ⁾ StarRelState StarRelState AllRelState
      (rel DimState)
  ≔ (A ≔ StarSquare, f ≔ star_square_transport_lift)

def bad_boundary
  : FixedTargetBoundary TransportLiftFamily DimState (suc. zero.)
  ≔ (source ≔ DimState, edge ≔ StarRelState, value ≔ suc. zero.)

def good_boundary
  : FixedTargetBoundary TransportLiftFamily DimState (suc. zero.)
  ≔ (source ≔ DimState, edge ≔ StarRelState, value ≔ zero.)

def bad_good_bridge
  : Br (FixedTargetBoundary TransportLiftFamily DimState (suc. zero.))
      bad_boundary good_boundary
  ≔ (
  source ≔ AllRelState,
  edge ≔ sym StarSquareState,
  value ≔ (ungel ≔ ()))

def good_witness
  : (FixedTargetFamily TransportLiftFamily DimState (suc. zero.)) .fibre
      good_boundary
  ≔ (ungel ≔ ())

def no_transport_only
  (tr : (s : TransportLiftFamily .base) (b : TransportLiftFamily .fibre s)
        (r t : FixedTargetBoundary TransportLiftFamily s b)
        (p : Br (FixedTargetBoundary TransportLiftFamily s b) r t) →
        (FixedTargetFamily TransportLiftFamily s b) .fibre t
        → (FixedTargetFamily TransportLiftFamily s b) .fibre r)
  : Empty
  ≔ (tr DimState (suc. zero.) bad_boundary good_boundary bad_good_bridge
       good_witness) .ungel

{` The weaker transport-only interface used in the section algorithm
is itself refuted for this ordinary two-way lift family. `}
def no_fixed_endpoint_transport
  (h : FixedEndpointTransport TransportLiftFamily)
  : Empty
  ≔ no_transport_only (h .right)
