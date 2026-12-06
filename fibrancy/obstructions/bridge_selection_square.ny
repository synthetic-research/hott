import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "root_eta"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/prescribed_bridge"
import "../comparison/tower_lifts"

def root_between (u v : Root) : Br Root u v ≔ [
| .root.1 ↦ Unit
| .root.p ↦ Gel (u.2 .root) (v.2 .root) (a b ↦ Unit)]

def BridgeSelection (A : Type) : Type ≔ codata [
| x .choose.p : (a : A.0) (b : A.1) → A.2 a b ]

def sel_unit : BridgeSelection Unit ≔ [ .choose.p ↦ a b ↦ () ]

def RRel : Br Type Unit Unit ≔ Gel Unit Unit (a b ↦ Root)

def sel_rrel : Br BridgeSelection RRel sel_unit sel_unit ≔ [
| .choose.1 ↦ a b ↦ (ungel ≔ r)
| .choose.p ⤇ a b ⤇ sym (ungel ≔ root_between (a.2 .ungel) (b.2 .ungel))]

def bad_root : Root ≔ [ .root.p ↦ Empty ]

def root_type (u : Root) : Type ≔ (rel u) .root

def root_distinct (p : eq Root r bad_root) : Empty
  ≔ outer.tr Type (X ↦ X) Unit Empty
      (outer.ap Root Type root_type r bad_root p) ()

def BadPair (p v : Root) : Type
  ≔ Pair (eq Root p bad_root) (h ↦ eq Root v bad_root)

def Allowed (p v : Root) : Type ≔ BadPair p v → Empty

def RSquare : Type⁽ᵖᵖ⁾ RRel RRel RRel (rel Unit) ≔ sig (
  x .ok : Allowed (x.20 .ungel) (x.12 .ungel) )

def empty_bridge (a b : Empty) : Br Empty a b ≔ match a [ ]

def allowed_bridge (p0 p1 v0 v1 : Root) (p2 : Br Root p0 p1)
  (v2 : Br Root v0 v1) (a : Allowed p0 v0) (b : Allowed p1 v1)
  : Br Allowed p2 v2 a b
  ≔ h ⤇ empty_bridge (a h.0) (b h.1)

def make_square (p q v : RRel () ()) (u : Br Unit () ())
  (h : Allowed (v .ungel) (q .ungel))
  : RSquare p q v u
  ≔ (ok ≔ h)

def make_square_type (p q v : RRel () ()) (u : Br Unit () ()) : Type
  ≔ RSquare p q v u

def rrel_bridge (u v : RRel () ()) : Br (RRel () ()) u v ≔ (
  ungel ≔ root_between (u .ungel) (v .ungel))

def connect_square (p0 q0 v0 : RRel () ()) (u0 : Br Unit () ())
  (p1 q1 v1 : RRel () ()) (u1 : Br Unit () ()) (a : RSquare p0 q0 v0 u0)
  (b : RSquare p1 q1 v1 u1)
  : Br make_square_type (rrel_bridge p0 p1) (rrel_bridge q0 q1)
      (rrel_bridge v0 v1) (rel u0) a b
  ≔ rel make_square (rrel_bridge p0 p1) (rrel_bridge q0 q1)
      (rrel_bridge v0 v1) (rel u0)
      (allowed_bridge (v0 .ungel) (v1 .ungel) (q0 .ungel) (q1 .ungel)
         (root_between (v0 .ungel) (v1 .ungel))
         (root_between (q0 .ungel) (q1 .ungel)) (a .ok) (b .ok))

def sel_rsquare
  : BridgeSelection⁽ᵖᵖ⁾ RSquare sel_rrel sel_rrel sel_rrel (rel sel_unit)
  ≔ [
| .choose.1 ↦ a b ⤇ (ok ≔ h ↦ root_distinct (h .fst))
| .choose.2 ↦ a b ⤇ sym (ok ≔ h ↦ root_distinct (h .snd))
| .choose.p ⤇ a b ⤇
    (connect_square a.02 a.12 a.20 a.21 b.02 b.12 b.20 b.21 a.22 b.22)⁽³¹²⁾]

def PointedBridgeSelectionState : Type ≔ sig (
  A : Type,
  t : BridgeSelection A,
  centre : A )

def PointedBridgeSelectionFamily : Family ≔ (
  base ≔ PointedBridgeSelectionState,
  fibre ≔ s ↦ s .A)

def bridge_selection_fill0 : FillAt zero. PointedBridgeSelectionFamily
  ≔ s ↦ s .centre

def bridge_selection_fill1 (r : BoundaryBase PointedBridgeSelectionFamily)
  : BoundaryFibre PointedBridgeSelectionFamily r
  ≔ r .s2 .t .choose (r .z0) (r .z1)

def SelUnit : PointedBridgeSelectionState ≔ (
  A ≔ Unit,
  t ≔ sel_unit,
  centre ≔ ())

def SelRel : Br PointedBridgeSelectionState SelUnit SelUnit ≔ (
  A ≔ RRel,
  t ≔ sel_rrel,
  centre ≔ (ungel ≔ r))

def SelSquare
  : PointedBridgeSelectionState⁽ᵖᵖ⁾ SelRel SelRel SelRel (rel SelUnit)
  ≔ (
  A ≔ RSquare,
  t ≔ sel_rsquare,
  centre ≔ (ok ≔ h ↦ root_distinct (h .fst)))

def sel_edge : BoundaryBase PointedBridgeSelectionFamily ≔ (
  s0 ≔ SelUnit,
  s1 ≔ SelUnit,
  s2 ≔ SelRel,
  z0 ≔ (),
  z1 ≔ ())

def sel_base_bridge
  : Br (BoundaryBase PointedBridgeSelectionFamily) sel_edge sel_edge
  ≔ (
  s0 ≔ SelRel,
  s1 ≔ rel SelUnit,
  s2 ≔ sym SelSquare,
  z0 ≔ (ungel ≔ bad_root),
  z1 ≔ ())

def bad_label : BoundaryFibre PointedBridgeSelectionFamily sel_edge ≔ (
  ungel ≔ bad_root)

def no_left_square
  (z : BoundaryFibre PointedBridgeSelectionFamily sel_edge)
  (w : Br (BoundaryFibre PointedBridgeSelectionFamily) sel_base_bridge z
         bad_label)
  : Empty
  ≔ (sym w) .ok (rfl., rfl.)

{` The same prescribed base bridge admits a complete seed. The
opposite endpoint may be changed freely, but the specified bad
target cannot be lifted over this bridge at all. `}
def good_label : BoundaryFibre PointedBridgeSelectionFamily sel_edge ≔ (
  ungel ≔ r)

def seed_square
  : Br (BoundaryFibre PointedBridgeSelectionFamily) sel_base_bridge
      good_label good_label
  ≔ sym (ok ≔ h ↦ root_distinct (h .snd))

def no_dimension_one_lifts
  (l : LiftOps (BoundaryBase PointedBridgeSelectionFamily)
         (BoundaryFibre PointedBridgeSelectionFamily))
  : Empty
  ≔
  let w ≔ l .left sel_edge sel_edge sel_base_bridge bad_label in
  no_left_square (w .fst) (w .snd)

def no_dimension_two_fill
  (f : FillAt (suc. (suc. zero.)) PointedBridgeSelectionFamily)
  : Empty
  ≔ no_left_square good_label
      (f
         (s0 ≔ sel_edge,
          s1 ≔ sel_edge,
          s2 ≔ sel_base_bridge,
          z0 ≔ good_label,
          z1 ≔ bad_label))

{` At depth zero endpoint replacement is unconditional over every
prescribed bridge. Its higher action exists as for any function. `}
def bridge_selection_replace0
  (r : BoundaryBase PointedBridgeSelectionFamily)
  (w : BoundaryFibre PointedBridgeSelectionFamily r)
  (a : PointedBridgeSelectionFamily .fibre (r .s0))
  (b : PointedBridgeSelectionFamily .fibre (r .s1))
  : rel (PointedBridgeSelectionFamily .fibre) (r .s2) a b
  ≔ r .s2 .t .choose a b

{` Even a one-sided endpoint replacement with a freely chosen
source cannot follow from the zero-depth replacement and seed. `}
def bridge_selection_fixed_replacement0
  : FixedEndpointReplacement PointedBridgeSelectionFamily
  ≔ (
  target ≔ r w b ↦ bridge_selection_replace0 r w (r .z0) b,
  source ≔ r w a ↦ bridge_selection_replace0 r w a (r .z1))

def seed_boundary1
  : BoundaryBase (boundary_n (suc. zero.) PointedBridgeSelectionFamily)
  ≔ (
  s0 ≔ sel_edge,
  s1 ≔ sel_edge,
  s2 ≔ sel_base_bridge,
  z0 ≔ good_label,
  z1 ≔ good_label)

def no_fixed_replacement1
  (h : FixedEndpointReplacement
         (boundary_n (suc. zero.) PointedBridgeSelectionFamily))
  : Empty
  ≔ no_left_square good_label
      (h .target seed_boundary1 seed_square bad_label)

{` The target is prescribed, the entire source witness may be chosen.
Even the existence of a full seed does not help. `}
def no_seeded_left_extension
  (extend : (r
            : BoundaryBase
                (boundary_n (suc. zero.) PointedBridgeSelectionFamily)) →
            BoundaryFibre
              (boundary_n (suc. zero.) PointedBridgeSelectionFamily) r →
            (b : BoundaryFibre PointedBridgeSelectionFamily (r .s1))
            → Pair (BoundaryFibre PointedBridgeSelectionFamily (r .s0))
                (a ↦
                 rel (BoundaryFibre PointedBridgeSelectionFamily) (r .s2) a
                   b))
  : Empty
  ≔
  let w ≔ extend seed_boundary1 seed_square bad_label in
  no_left_square (w .fst) (w .snd)

{` The failure occurs despite complete fillers at both lower depths.
The functions carry their genuine higher parametric actions. `}
def no_generic_successor
  (h : (G : Family) → FillAt zero. G → FillAt (suc. zero.) G
       → FillAt (suc. (suc. zero.)) G)
  : Empty
  ≔ no_dimension_two_fill
      (h PointedBridgeSelectionFamily bridge_selection_fill0
         bridge_selection_fill1)

