import "../boundary/boundary_tower"
import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../boundary/uniform_selection"
import "../boundary/fixed_endpoint_transport"
import "../comparison/tower_lifts"
import "root_eta"

def WeakFib (A : Type) : Type ≔ codata [
| x .trr.p : A.0 → A.1
| x .trl.p : A.1 → A.0
| x .liftr.p : (a : A.0) → A.2 a (x.2 .trr a)
| x .liftl.p : (b : A.1) → A.2 (x.2 .trl b) b ]

def weak_unit : WeakFib Unit ≔ [
| .trr.p ↦ a ↦ ()
| .trl.p ↦ a ↦ ()
| .liftr.p ↦ a ↦ ()
| .liftl.p ↦ a ↦ ()]

def DRel : Br Type Unit Unit ≔ Gel Unit Unit (a b ↦ Dim)

def weak_drel : Br WeakFib DRel weak_unit weak_unit ≔ [
| .trr.1 ↦ a ↦ ()
| .trl.1 ↦ a ↦ ()
| .liftr.1 ↦ a ↦ (ungel ≔ zero.)
| .liftl.1 ↦ a ↦ (ungel ≔ zero.)
| .trr.p ⤇ a ⤇ a.2
| .trl.p ⤇ a ⤇ a.2
| .liftr.p ⤇ a ⤇ sym (rel (a.2))
| .liftl.p ⤇ a ⤇ sym (rel (a.2))]

def OK (p v : Dim) : Type ≔ match p [
| zero. ↦ Unit
| suc. k ↦ match v [ zero. ↦ Unit | suc. l ↦ Empty ]]

def ok_zero (p : Dim) : OK p zero. ≔ match p [ zero. ↦ () | suc. k ↦ () ]

def DSquare : Type⁽ᵖᵖ⁾ DRel DRel DRel (rel Unit) ≔ sig (
  x .ok : OK (x.20 .ungel) (x.12 .ungel) )

def weak_square
  : WeakFib⁽ᵖᵖ⁾ DSquare weak_drel weak_drel weak_drel (rel weak_unit)
  ≔ [
| .trr.1 ↦ a ⤇ a.2
| .trl.1 ↦ a ⤇ a.2
| .liftr.1 ↦ a ⤇ (ok ≔ ())
| .liftl.1 ↦ a ⤇ (ok ≔ ())
| .trr.2 ↦ a ⤇ ()
| .trl.2 ↦ a ⤇ (ungel ≔ zero.)
| .liftr.2 ↦ a ⤇ sym (ok ≔ ok_zero (a.2 .ungel))
| .liftl.2 ↦ a ⤇ sym (ok ≔ ())
| .trr.p ⤇ a ⤇ a.22
| .trl.p ⤇ a ⤇ a.22
| .liftr.p ⤇ a ⤇ a.22⁽ᵖ¹²⁾
| .liftl.p ⤇ a ⤇ a.22⁽ᵖ¹²⁾]

def WeakState : Type ≔ sig ( A : Type, f : WeakFib A )

def WeakFamily : Family ≔ (base ≔ WeakState, fibre ≔ s ↦ s .A)

def weak_lifts : LiftOps (WeakFamily .base) (WeakFamily .fibre) ≔ (
  right ≔ s0 s1 s2 a ↦ (s2 .f .trr a, s2 .f .liftr a),
  left ≔ s0 s1 s2 b ↦ (s2 .f .trl b, s2 .f .liftl b))

def WUnit : WeakState ≔ (A ≔ Unit, f ≔ weak_unit)

def WRel : Br WeakState WUnit WUnit ≔ (A ≔ DRel, f ≔ weak_drel)

def WSquare : WeakState⁽ᵖᵖ⁾ WRel WRel WRel (rel WUnit) ≔ (
  A ≔ DSquare,
  f ≔ weak_square)

def rb : RightBoundary WeakFamily WUnit () ≔ (
  source ≔ WUnit,
  edge ≔ WRel,
  value ≔ ())

def rb_bridge : Br (RightBoundary WeakFamily WUnit ()) rb rb ≔ (
  source ≔ WRel,
  edge ≔ sym WSquare,
  value ≔ (ungel ≔ suc. zero.))

def rb_witness : (RightRelative WeakFamily WUnit ()) .fibre rb ≔ (
  ungel ≔ suc. zero.)

def no_fixed_rebase (h : FixedRebase WeakFamily) : Empty ≔
  let w ≔ h .right WUnit () rb rb rb_bridge rb_witness in
  (sym (w .snd)) .ok

{` Stronger example: the prescribed opposite value has no relative
witness at the source at all. Both axes still have the weak lifts. `}
def weak_dim : WeakFib Dim ≔ [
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

def star_weak : Br WeakFib StarRel weak_dim weak_dim ≔ [
| .trr.1 ↦ a ↦ zero.
| .trl.1 ↦ a ↦ zero.
| .liftr.1 ↦ a ↦ (ungel ≔ star_zero_right a)
| .liftl.1 ↦ a ↦ (ungel ≔ ())
| .trr.p ⤇ a ⤇ a.2
| .trl.p ⤇ a ⤇ a.2
| .liftr.p ⤇ a ⤇ sym (rel (a.2))
| .liftl.p ⤇ a ⤇ sym (rel (a.2))]

def AllRel : Br Type Dim Dim ≔ Gel Dim Dim (a b ↦ Unit)

def all_weak : Br WeakFib AllRel weak_dim weak_dim ≔ [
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

def star_square_weak
  : WeakFib⁽ᵖᵖ⁾ StarSquare star_weak star_weak all_weak (rel weak_dim)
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

def WDim : WeakState ≔ (A ≔ Dim, f ≔ weak_dim)

def WStar : Br WeakState WDim WDim ≔ (A ≔ StarRel, f ≔ star_weak)

def WAll : Br WeakState WDim WDim ≔ (A ≔ AllRel, f ≔ all_weak)

def WStarSquare : WeakState⁽ᵖᵖ⁾ WStar WStar WAll (rel WDim) ≔ (
  A ≔ StarSquare,
  f ≔ star_square_weak)

def bad_boundary : RightBoundary WeakFamily WDim (suc. zero.) ≔ (
  source ≔ WDim,
  edge ≔ WStar,
  value ≔ suc. zero.)

def good_boundary : RightBoundary WeakFamily WDim (suc. zero.) ≔ (
  source ≔ WDim,
  edge ≔ WStar,
  value ≔ zero.)

def bad_good_bridge
  : Br (RightBoundary WeakFamily WDim (suc. zero.)) bad_boundary
      good_boundary
  ≔ (source ≔ WAll, edge ≔ sym WStarSquare, value ≔ (ungel ≔ ()))

def good_witness
  : (RightRelative WeakFamily WDim (suc. zero.)) .fibre good_boundary
  ≔ (ungel ≔ ())

def no_transport_only
  (tr : (s : WeakFamily .base) (b : WeakFamily .fibre s)
        (r t : RightBoundary WeakFamily s b)
        (p : Br (RightBoundary WeakFamily s b) r t) →
        (RightRelative WeakFamily s b) .fibre t
        → (RightRelative WeakFamily s b) .fibre r)
  : Empty
  ≔ (tr WDim (suc. zero.) bad_boundary good_boundary bad_good_bridge
       good_witness) .ungel

{` The weaker transport-only interface used in the section algorithm
is itself refuted for this ordinary two-way lift family. `}
def no_fixed_transport (h : FixedTransport WeakFamily) : Empty
  ≔ no_transport_only (h .right)
