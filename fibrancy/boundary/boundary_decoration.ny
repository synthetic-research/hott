import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "fresh_boundary"

{` Parameters decorate the base, not the witness. A packed parameter
includes all cells of its dependent family, not independent faces. `}
def DecoratedFamily (G : Family) (I : G .base → Type) : Family ≔ (
  base ≔ Pair (G .base) I,
  fibre ≔ s ↦ G .fibre (s .fst))

def BoundaryParam (G : Family) (I : G .base → Type) (r : BoundaryBase G)
  : Type
  ≔ CellFibre (G .base) I (lo ≔ r .s0, hi ≔ r .s1, mid ≔ r .s2)

def decorate_boundary_base (G : Family) (I : G .base → Type)
  (s : (DecoratedFamily (boundary_family G) (BoundaryParam G I)) .base)
  : BoundaryBase (DecoratedFamily G I)
  ≔
  let r ≔ s .fst in
  let p ≔ s .snd in
  (s0 ≔ (r .s0, p .fst),
   s1 ≔ (r .s1, p .snd .fst),
   s2 ≔ (r .s2, p .snd .snd),
   z0 ≔ r .z0,
   z1 ≔ r .z1)

def decorate_boundary_rep (G : Family) (I : G .base → Type)
  : Rep (DecoratedFamily (boundary_family G) (BoundaryParam G I))
      (boundary_family (DecoratedFamily G I))
  ≔ (
  base ≔ decorate_boundary_base G I,
  fibre ≔ s ↦ id_eqv (BoundaryFibre G (s .fst)))

def ParameterAt (n : Dim) (G : Family) (I : G .base → Type)
  : (boundary_n n G) .base → Type
  ≔ match n [
| zero. ↦ I
| suc. k ↦ BoundaryParam (boundary_n k G) (ParameterAt k G I)]

def decorate_n (n : Dim) (G : Family) (I : G .base → Type)
  : Rep (DecoratedFamily (boundary_n n G) (ParameterAt n G I))
      (boundary_n n (DecoratedFamily G I))
  ≔ match n [
| zero. ↦ rep_id (DecoratedFamily G I)
| suc. k ↦
    rep_compose
      (DecoratedFamily (boundary_n (suc. k) G) (ParameterAt (suc. k) G I))
      (boundary_family
         (DecoratedFamily (boundary_n k G) (ParameterAt k G I)))
      (boundary_n (suc. k) (DecoratedFamily G I))
      (decorate_boundary_rep (boundary_n k G) (ParameterAt k G I))
      (rep_boundary (DecoratedFamily (boundary_n k G) (ParameterAt k G I))
         (boundary_n k (DecoratedFamily G I)) (decorate_n k G I))]

{` A fresh observation may have an extra complete compatible input
cell. Its parameter type is computed only from the given boundary,
before any missing interior value has been selected. `}
def FreshParam (n : Dim) (G : Family) (I : (CompleteFamily G) .base → Type)
  (x : Cell ((boundary_n n G) .base))
  : Type
  ≔ ParameterAt n (CompleteFamily G) I (interchange_n n G .base x)

def fresh_param_boundary (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (x : Cell ((boundary_n n G) .base)) (p : FreshParam n G I x)
  : (boundary_n n H) .base
  ≔
  let u ≔ interchange_n n G in
  let v ≔ decorate_n n (CompleteFamily G) I in
  (map_n n (DecoratedFamily (CompleteFamily G) I) H m) .base
    (v .base (u .base x, p))

def fresh_param_observe (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (x : Cell ((boundary_n n G) .base)) (p : FreshParam n G I x)
  (z : (CompleteFamily (boundary_n n G)) .fibre x)
  : (boundary_n n H) .fibre (fresh_param_boundary n G H I m x p)
  ≔
  let u ≔ interchange_n n G in
  let v ≔ decorate_n n (CompleteFamily G) I in
  let s
    : (DecoratedFamily (boundary_n n (CompleteFamily G))
         (ParameterAt n (CompleteFamily G) I)) .base ≔ (u .base x, p) in
  (map_n n (DecoratedFamily (CompleteFamily G) I) H m) .fibre (v .base s)
    (v .fibre s .fro (u .fibre x .fro z))
