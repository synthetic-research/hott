import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "backward_specs"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "comparison_tower"
import "../foundations/inner_contraction"
import "inner_criterion"
import "outer_criterion"
import "hereditary_criterion"
import "../boundary/closed_lift_presentation"

{` Two-sided ordinary lift operations on a fixed family. Only one endpoint
witness is prescribed. The other endpoint is part of the output. `}
def LiftOps (S : Type) (T : S → Type) : Type ≔ sig (
  right : (s0 s1 : S) (s2 : Br S s0 s1) (a : T s0)
          → Pair (T s1) (b ↦ rel T s2 a b),
  left : (s0 s1 : S) (s2 : Br S s0 s1) (b : T s1)
         → Pair (T s0) (a ↦ rel T s2 a b) )

def ForwardTowerLifts : Type
  ≔ LiftOps (TowerBase ForwardFamily) (TowerFibre ForwardFamily)

def BackwardTowerLifts : Type
  ≔ LiftOps (TowerBase BackwardFamily) (TowerFibre BackwardFamily)

{` A closed tower has one fixed higher presentation, not one comatch
per numeral. These instantiate the generic three-method algebra. `}
def forward_lift_presentation (d : ForwardTowerLifts)
  : ClosedLiftPresentation (TowerBase ForwardFamily)
      (TowerFibre ForwardFamily)
  ≔ [
| .right.p ↦ d.0 .right
| .left.p ↦ d.0 .left
| .next.p ↦ tower_next ForwardFamily]

def backward_lift_presentation (d : BackwardTowerLifts)
  : ClosedLiftPresentation (TowerBase BackwardFamily)
      (TowerFibre BackwardFamily)
  ≔ [
| .right.p ↦ d.0 .right
| .left.p ↦ d.0 .left
| .next.p ↦ tower_next BackwardFamily]

def forward_presented_fibrant (d : ForwardTowerLifts)
  (s : TowerBase ForwardFamily)
  : isFibrant (TowerFibre ForwardFamily s)
  ≔ fibrant_presented (TowerBase ForwardFamily) (TowerFibre ForwardFamily)
      (forward_lift_presentation d) s

def backward_presented_fibrant (d : BackwardTowerLifts)
  (s : TowerBase BackwardFamily)
  : isFibrant (TowerFibre BackwardFamily s)
  ≔ fibrant_presented (TowerBase BackwardFamily)
      (TowerFibre BackwardFamily) (backward_lift_presentation d) s

{` Recover the existing full comparison result from the transport-only
interface. The inner contraction at depth zero was checked in XIV. `}
def TowerLiftPair : Type ≔ sig (
  forward : ForwardTowerLifts,
  backward : BackwardTowerLifts )

def tower_lifts_to_bisim (d : TowerLiftPair) (A B : Type) (e : Eqv A B)
  : isBisim (isFibrant A) (isFibrant B) (FibrancyComparison A B e)
  ≔ comparison_bisim_from_fibre_fibrancy A B e
      (fr ≔ Af ↦
         forward_presented_fibrant (d .forward)
           (n ≔ zero., s ≔ (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af)),
       fl ≔ Bf ↦
         backward_presented_fibrant (d .backward)
           (n ≔ zero., s ≔ (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf)))

{` Conversely, an all-dimensions filler supplies lifts by choosing the
opposite endpoint and using the full boundary representation. `}
def tower_right_from_fill (G : Family) (f : AllFillers G)
  (s0 s1 : TowerBase G) (s2 : Br (TowerBase G) s0 s1) (a : TowerFibre G s0)
  : Pair (TowerFibre G s1) (b ↦ rel (TowerFibre G) s2 a b)
  ≔
  let b ≔ tower_choose G f s1 in
  let k ≔ tower_next G s0 s1 s2 a b in
  (b, k .snd .to (tower_choose G f (k .fst)))

def tower_left_from_fill (G : Family) (f : AllFillers G)
  (s0 s1 : TowerBase G) (s2 : Br (TowerBase G) s0 s1) (b : TowerFibre G s1)
  : Pair (TowerFibre G s0) (a ↦ rel (TowerFibre G) s2 a b)
  ≔
  let a ≔ tower_choose G f s0 in
  let k ≔ tower_next G s0 s1 s2 a b in
  (a, k .snd .to (tower_choose G f (k .fst)))

def tower_lifts_from_fill (G : Family) (f : AllFillers G)
  : LiftOps (TowerBase G) (TowerFibre G)
  ≔ (right ≔ tower_right_from_fill G f, left ≔ tower_left_from_fill G f)

def tower_lifts_from_bisim (b : ComparisonBisimulation) : TowerLiftPair ≔
  let f ≔ fillers_from_comparison_bisim b in
  (forward ≔ tower_lifts_from_fill ForwardFamily (f .forward),
   backward ≔ tower_lifts_from_fill BackwardFamily (f .backward))

