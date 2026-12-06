import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "comparison_tower"
import "tower_lifts"

{` The ordinary lift operations need only be given at a common index.
The mixed-index tower bridge is eliminated by dim_bridge_elim. `}
def DiagonalLifts (G : Family) : Type
  ≔ (n : Dim) → LiftOps ((boundary_n n G) .base) ((boundary_n n G) .fibre)

def TowerRight (G : Family) (n0 n1 : Dim) (d : Br Dim n0 n1) : Type
  ≔ (s0 : (boundary_n n0 G) .base) (s1 : (boundary_n n1 G) .base)
    (s2 : Br (n ↦ (boundary_n n G) .base) d s0 s1)
    (a : (boundary_n n0 G) .fibre s0)
    → Pair ((boundary_n n1 G) .fibre s1)
        (b ↦ (rel (n ↦ (boundary_n n G) .fibre) d) s2 a b)

def TowerLeft (G : Family) (n0 n1 : Dim) (d : Br Dim n0 n1) : Type
  ≔ (s0 : (boundary_n n0 G) .base) (s1 : (boundary_n n1 G) .base)
    (s2 : Br (n ↦ (boundary_n n G) .base) d s0 s1)
    (b : (boundary_n n1 G) .fibre s1)
    → Pair ((boundary_n n0 G) .fibre s0)
        (a ↦ (rel (n ↦ (boundary_n n G) .fibre) d) s2 a b)

def diagonal_tower_lifts (G : Family) (l : DiagonalLifts G)
  : LiftOps (TowerBase G) (TowerFibre G)
  ≔ (
  right ≔ s0 s1 s2 a ↦
    dim_bridge_elim (TowerRight G) (n ↦ l n .right) (s0 .n) (s1 .n) (s2 .n)
      (s0 .s) (s1 .s) (s2 .s) a,
  left ≔ s0 s1 s2 b ↦
    dim_bridge_elim (TowerLeft G) (n ↦ l n .left) (s0 .n) (s1 .n) (s2 .n)
      (s0 .s) (s1 .s) (s2 .s) b)

def tower_diagonal_lifts (G : Family)
  (l : LiftOps (TowerBase G) (TowerFibre G))
  : DiagonalLifts G
  ≔ n ↦ (
  right ≔ s0 s1 s2 a ↦
    l .right (n ≔ n, s ≔ s0) (n ≔ n, s ≔ s1) (n ≔ rel n, s ≔ s2) a,
  left ≔ s0 s1 s2 b ↦
    l .left (n ≔ n, s ≔ s0) (n ≔ n, s ≔ s1) (n ≔ rel n, s ≔ s2) b)

{` A fixed dimension lift uses the next-depth filler, but does not
have to return a bridge at an arbitrarily specified opposite value.
This is the constructive direction from the stronger finite data. `}
def lifts_from_two_depths (G : Family) (n : Dim) (f : FillAt n G)
  (g : FillAt (suc. n) G)
  : LiftOps ((boundary_n n G) .base) ((boundary_n n G) .fibre)
  ≔ (
  right ≔ s0 s1 s2 a ↦
    let b ≔ f s1 in
    (b, g (s0 ≔ s0, s1 ≔ s1, s2 ≔ s2, z0 ≔ a, z1 ≔ b)),
  left ≔ s0 s1 s2 b ↦
    let a ≔ f s0 in
    (a, g (s0 ≔ s0, s1 ≔ s1, s2 ≔ s2, z0 ≔ a, z1 ≔ b)))

def diagonal_from_fillers (G : Family) (f : AllFillers G) : DiagonalLifts G
  ≔ n ↦ lifts_from_two_depths G n (f n) (f (suc. n))

def ComparisonDiagonalLifts : Type ≔ sig (
  forward : DiagonalLifts ForwardFamily,
  backward : DiagonalLifts BackwardFamily )

def diagonal_comparison_bisim (l : ComparisonDiagonalLifts)
  : ComparisonBisimulation
  ≔ tower_lifts_to_bisim
      (forward ≔ diagonal_tower_lifts ForwardFamily (l .forward),
       backward ≔ diagonal_tower_lifts BackwardFamily (l .backward))

def diagonal_comparison_from_bisim (b : ComparisonBisimulation)
  : ComparisonDiagonalLifts
  ≔
  let f ≔ fillers_from_comparison_bisim b in
  (forward ≔ diagonal_from_fillers ForwardFamily (f .forward),
   backward ≔ diagonal_from_fillers BackwardFamily (f .backward))
