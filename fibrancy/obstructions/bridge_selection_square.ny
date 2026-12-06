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

def WeakHereditary (A : Type) : Type ≔ codata [
| x .choose.p : (a : A.0) (b : A.1) → A.2 a b ]

def wh_unit : WeakHereditary Unit ≔ [ .choose.p ↦ a b ↦ () ]

def RRel : Br Type Unit Unit ≔ Gel Unit Unit (a b ↦ Root)

def wh_rrel : Br WeakHereditary RRel wh_unit wh_unit ≔ [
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

def wh_rsquare
  : WeakHereditary⁽ᵖᵖ⁾ RSquare wh_rrel wh_rrel wh_rrel (rel wh_unit)
  ≔ [
| .choose.1 ↦ a b ⤇ (ok ≔ h ↦ root_distinct (h .fst))
| .choose.2 ↦ a b ⤇ sym (ok ≔ h ↦ root_distinct (h .snd))
| .choose.p ⤇ a b ⤇
    (connect_square a.02 a.12 a.20 a.21 b.02 b.12 b.20 b.21 a.22 b.22)⁽³¹²⁾]

def WeakHereditaryState : Type ≔ sig (
  A : Type,
  t : WeakHereditary A,
  centre : A )

def WeakHereditaryFamily : Family ≔ (
  base ≔ WeakHereditaryState,
  fibre ≔ s ↦ s .A)

def weak_fill0 : FillAt zero. WeakHereditaryFamily ≔ s ↦ s .centre

def weak_fill1 (r : BoundaryBase WeakHereditaryFamily)
  : BoundaryFibre WeakHereditaryFamily r
  ≔ r .s2 .t .choose (r .z0) (r .z1)

def WHUnit : WeakHereditaryState ≔ (A ≔ Unit, t ≔ wh_unit, centre ≔ ())

def WHRel : Br WeakHereditaryState WHUnit WHUnit ≔ (
  A ≔ RRel,
  t ≔ wh_rrel,
  centre ≔ (ungel ≔ r))

def WHSquare : WeakHereditaryState⁽ᵖᵖ⁾ WHRel WHRel WHRel (rel WHUnit) ≔ (
  A ≔ RSquare,
  t ≔ wh_rsquare,
  centre ≔ (ok ≔ h ↦ root_distinct (h .fst)))

def wh_edge : BoundaryBase WeakHereditaryFamily ≔ (
  s0 ≔ WHUnit,
  s1 ≔ WHUnit,
  s2 ≔ WHRel,
  z0 ≔ (),
  z1 ≔ ())

def wh_base_bridge : Br (BoundaryBase WeakHereditaryFamily) wh_edge wh_edge
  ≔ (
  s0 ≔ WHRel,
  s1 ≔ rel WHUnit,
  s2 ≔ sym WHSquare,
  z0 ≔ (ungel ≔ bad_root),
  z1 ≔ ())

def bad_label : BoundaryFibre WeakHereditaryFamily wh_edge ≔ (
  ungel ≔ bad_root)

def no_left_square (z : BoundaryFibre WeakHereditaryFamily wh_edge)
  (w : Br (BoundaryFibre WeakHereditaryFamily) wh_base_bridge z bad_label)
  : Empty
  ≔ (sym w) .ok (rfl., rfl.)

{` The same prescribed base bridge admits a complete seed. The
opposite endpoint may be changed freely, but the specified bad
target cannot be lifted over this bridge at all. `}
def good_label : BoundaryFibre WeakHereditaryFamily wh_edge ≔ (ungel ≔ r)

def seed_square
  : Br (BoundaryFibre WeakHereditaryFamily) wh_base_bridge good_label
      good_label
  ≔ sym (ok ≔ h ↦ root_distinct (h .snd))

def no_dimension_one_lifts
  (l : LiftOps (BoundaryBase WeakHereditaryFamily)
         (BoundaryFibre WeakHereditaryFamily))
  : Empty
  ≔
  let w ≔ l .left wh_edge wh_edge wh_base_bridge bad_label in
  no_left_square (w .fst) (w .snd)

def no_dimension_two_fill
  (f : FillAt (suc. (suc. zero.)) WeakHereditaryFamily)
  : Empty
  ≔ no_left_square good_label
      (f
         (s0 ≔ wh_edge,
          s1 ≔ wh_edge,
          s2 ≔ wh_base_bridge,
          z0 ≔ good_label,
          z1 ≔ bad_label))

{` At depth zero endpoint replacement is unconditional over every
prescribed bridge. Its higher action exists as for any function. `}
def weak_replace0 (r : BoundaryBase WeakHereditaryFamily)
  (w : BoundaryFibre WeakHereditaryFamily r)
  (a : WeakHereditaryFamily .fibre (r .s0))
  (b : WeakHereditaryFamily .fibre (r .s1))
  : rel (WeakHereditaryFamily .fibre) (r .s2) a b
  ≔ r .s2 .t .choose a b

{` Even a one-sided endpoint replacement with a freely chosen
source cannot follow from the zero-depth replacement and seed. `}
def weak_fixed_replacement0 : FixedEndpointReplacement WeakHereditaryFamily
  ≔ (
  target ≔ r w b ↦ weak_replace0 r w (r .z0) b,
  source ≔ r w a ↦ weak_replace0 r w a (r .z1))

def seed_boundary1
  : BoundaryBase (boundary_n (suc. zero.) WeakHereditaryFamily)
  ≔ (
  s0 ≔ wh_edge,
  s1 ≔ wh_edge,
  s2 ≔ wh_base_bridge,
  z0 ≔ good_label,
  z1 ≔ good_label)

def no_fixed_replacement1
  (h : FixedEndpointReplacement
         (boundary_n (suc. zero.) WeakHereditaryFamily))
  : Empty
  ≔ no_left_square good_label
      (h .target seed_boundary1 seed_square bad_label)

{` The target is prescribed, the entire source witness may be chosen.
Even the existence of a full seed does not help. `}
def no_seeded_left_extension
  (extend : (r
            : BoundaryBase (boundary_n (suc. zero.) WeakHereditaryFamily)) →
            BoundaryFibre (boundary_n (suc. zero.) WeakHereditaryFamily) r →
            (b : BoundaryFibre WeakHereditaryFamily (r .s1))
            → Pair (BoundaryFibre WeakHereditaryFamily (r .s0))
                (a ↦ rel (BoundaryFibre WeakHereditaryFamily) (r .s2) a b))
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
  ≔ no_dimension_two_fill (h WeakHereditaryFamily weak_fill0 weak_fill1)

