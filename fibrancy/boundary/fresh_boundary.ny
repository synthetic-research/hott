import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"

{` A complete cell includes both endpoint witnesses and its interior.
Unlike BoundaryBase, it does not require those witnesses in the base. `}
def CompleteFamily (G : Family) : Family ≔ (
  base ≔ Cell (G .base),
  fibre ≔ CellFibre (G .base) (G .fibre))

{` Interchange the complete fresh axis with one prescribed boundary axis.
The two new endpoint witnesses include their actual fresh bridges. `}
def interchange_base (G : Family) (x : Cell (BoundaryBase G))
  : BoundaryBase (CompleteFamily G)
  ≔ (
  s0 ≔ (lo ≔ x .lo .s0, hi ≔ x .hi .s0, mid ≔ x .mid .s0),
  s1 ≔ (lo ≔ x .lo .s1, hi ≔ x .hi .s1, mid ≔ x .mid .s1),
  s2 ≔ (lo ≔ x .lo .s2, hi ≔ x .hi .s2, mid ≔ sym (x .mid .s2)),
  z0 ≔ (x .lo .z0, (x .hi .z0, x .mid .z0)),
  z1 ≔ (x .lo .z1, (x .hi .z1, x .mid .z1)))

def interchange_eqv (G : Family) (x : Cell (BoundaryBase G))
  : Eqv (BoundaryFibre (CompleteFamily G) (interchange_base G x))
      ((CompleteFamily (boundary_family G)) .fibre x)
  ≔ (
  to ≔ z ↦ (z .fst, (z .snd .fst, sym (z .snd .snd))),
  fro ≔ z ↦ (z .fst, (z .snd .fst, sym (z .snd .snd))),
  fro_to ≔ z ↦ rfl.,
  to_fro ≔ z ↦ rfl.,
  to_fro_to ≔ z ↦ rfl.)

def interchange_rep (G : Family)
  : Rep (CompleteFamily (boundary_family G))
      (boundary_family (CompleteFamily G))
  ≔ (base ≔ interchange_base G, fibre ≔ interchange_eqv G)

def interchange_n (n : Dim) (G : Family)
  : Rep (CompleteFamily (boundary_n n G)) (boundary_n n (CompleteFamily G))
  ≔ match n [
| zero. ↦ rep_id (CompleteFamily G)
| suc. k ↦
    rep_compose (CompleteFamily (boundary_n (suc. k) G))
      (boundary_family (CompleteFamily (boundary_n k G)))
      (boundary_family (boundary_n k (CompleteFamily G)))
      (interchange_rep (boundary_n k G))
      (rep_boundary (CompleteFamily (boundary_n k G))
         (boundary_n k (CompleteFamily G)) (interchange_n k G))]

{` A fresh observation takes a complete cell, but its specification must
depend only on the base cell, not on the missing interior witnesses. `}
def fresh_boundary (n : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H) (x : Cell ((boundary_n n G) .base))
  : (boundary_n n H) .base
  ≔ (map_n n (CompleteFamily G) H m) .base (interchange_n n G .base x)

def fresh_observe (n : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H) (x : Cell ((boundary_n n G) .base))
  (z : (CompleteFamily (boundary_n n G)) .fibre x)
  : (boundary_n n H) .fibre (fresh_boundary n G H m x)
  ≔
  let u ≔ interchange_n n G in
  (map_n n (CompleteFamily G) H m) .fibre (u .base x) (u .fibre x .fro z)

def fresh_fill (n : Dim) (G H : Family) (m : FamMap (CompleteFamily G) H)
  (f : FillAt n H) (x : Cell ((boundary_n n G) .base))
  : (boundary_n n H) .fibre (fresh_boundary n G H m x)
  ≔ f (fresh_boundary n G H m x)
