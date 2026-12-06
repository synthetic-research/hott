import "../comparison/backward_specs"
import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "hereditary_inhabitance"
import "uniform_selection"
import "boundary_tower"

{` A representation map changes the boundary state but retains the whole
fibre by outer equivalence. Unlike a bare projection, this is enough
to pull back a filler with arbitrary prescribed endpoint witnesses. `}
def Rep (G H : Family) : Type ≔ sig (
  base : G .base → H .base,
  fibre : (s : G .base) → Eqv (H .fibre (base s)) (G .fibre s) )

def rep_id (G : Family) : Rep G G ≔ (
  base ≔ s ↦ s,
  fibre ≔ s ↦ id_eqv (G .fibre s))

def rep_compose (G H K : Family) (u : Rep G H) (v : Rep H K) : Rep G K ≔ (
  base ≔ s ↦ v .base (u .base s),
  fibre ≔ s ↦
    compose_eqv (K .fibre (v .base (u .base s))) (H .fibre (u .base s))
      (G .fibre s) (v .fibre (u .base s)) (u .fibre s))

def rep_boundary_base (G H : Family) (u : Rep G H) (r : BoundaryBase G)
  : BoundaryBase H
  ≔ (
  s0 ≔ u .base (r .s0),
  s1 ≔ u .base (r .s1),
  s2 ≔ rel (u .base) (r .s2),
  z0 ≔ u .fibre (r .s0) .fro (r .z0),
  z1 ≔ u .fibre (r .s1) .fro (r .z1))

def rep_boundary (G H : Family) (u : Rep G H)
  : Rep (boundary_family G) (boundary_family H)
  ≔ (
  base ≔ rep_boundary_base G H u,
  fibre ≔ r ↦
    bridge_equiv (H .fibre (u .base (r .s0))) (H .fibre (u .base (r .s1)))
      (rel (H .fibre) (rel (u .base) (r .s2))) (G .fibre (r .s0))
      (G .fibre (r .s1)) (rel (G .fibre) (r .s2)) (u .fibre (r .s0))
      (u .fibre (r .s1)) (rel (u .fibre) (r .s2)) (r .z0) (r .z1))

def rep_n (n : Dim) (G H : Family) (u : Rep G H)
  : Rep (boundary_n n G) (boundary_n n H)
  ≔ match n [
| zero. ↦ u
| suc. k ↦ rep_boundary (boundary_n k G) (boundary_n k H) (rep_n k G H u)]

def FillAt (n : Dim) (G : Family) : Type
  ≔ (s : (boundary_n n G) .base) → (boundary_n n G) .fibre s

def pull_fill (G H : Family) (u : Rep G H) (f : FillAt zero. H)
  : FillAt zero. G
  ≔ s ↦ u .fibre s .to (f (u .base s))

def pull_fill_n (n : Dim) (G H : Family) (u : Rep G H) (f : FillAt n H)
  : FillAt n G
  ≔ pull_fill (boundary_n n G) (boundary_n n H) (rep_n n G H u) f

{` General forward maps suffice to extract prescribed observations;
they are not used to pull a filler back into the original fibre. `}
def FamMap (G H : Family) : Type ≔ sig (
  base : G .base → H .base,
  fibre : (s : G .base) → G .fibre s → H .fibre (base s) )

def map_boundary (G H : Family) (u : FamMap G H)
  : FamMap (boundary_family G) (boundary_family H)
  ≔ (
  base ≔ r ↦ (
    s0 ≔ u .base (r .s0),
    s1 ≔ u .base (r .s1),
    s2 ≔ rel (u .base) (r .s2),
    z0 ≔ u .fibre (r .s0) (r .z0),
    z1 ≔ u .fibre (r .s1) (r .z1)),
  fibre ≔ r z ↦ rel (u .fibre) (r .s2) z)

def map_n (n : Dim) (G H : Family) (u : FamMap G H)
  : FamMap (boundary_n n G) (boundary_n n H)
  ≔ match n [
| zero. ↦ u
| suc. k ↦ map_boundary (boundary_n k G) (boundary_n k H) (map_n k G H u)]

{` Shift is a real representation of the two iterations, not a
definitional equality at a variable dimension index. `}
def shift_rep (n : Dim) (G : Family)
  : Rep (boundary_n (suc. n) G) (boundary_n n (boundary_family G))
  ≔ match n [
| zero. ↦ rep_id (boundary_family G)
| suc. k ↦
    rep_boundary (boundary_n (suc. k) G) (boundary_n k (boundary_family G))
      (shift_rep k G)]
