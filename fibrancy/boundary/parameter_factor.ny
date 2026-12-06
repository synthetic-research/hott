import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "boundary_decoration"
import "parameter_selection"

{` Direct decorated maps: unlike Rep, these require no inverse on the
target fibre. Their boundary action uses the original supplied faces. `}
def map_compose (G H K : Family) (u : FamMap G H) (v : FamMap H K)
  : FamMap G K
  ≔ (
  base ≔ s ↦ v .base (u .base s),
  fibre ≔ s z ↦ v .fibre (u .base s) (u .fibre s z))

def DecAt (n : Dim) (G : Family) (I : G .base → Type) : Family
  ≔ DecoratedFamily (boundary_n n G) (ParameterAt n G I)

def dec_step (G : Family) (I : G .base → Type)
  : FamMap (DecoratedFamily (boundary_family G) (BoundaryParam G I))
      (boundary_family (DecoratedFamily G I))
  ≔ (base ≔ decorate_boundary_base G I, fibre ≔ s z ↦ z)

def dec_apply_n (n : Dim) (G H : Family) (I : G .base → Type)
  (m : FamMap (DecoratedFamily G I) H)
  : FamMap (DecAt n G I) (boundary_n n H)
  ≔ match n [
| zero. ↦ m
| suc. k ↦
    map_compose (DecAt (suc. k) G I) (boundary_family (DecAt k G I))
      (boundary_n (suc. k) H)
      (dec_step (boundary_n k G) (ParameterAt k G I))
      (map_boundary (DecAt k G I) (boundary_n k H) (dec_apply_n k G H I m))]

def dec_change (n : Dim) (G : Family) (I J : G .base → Type)
  (f : (s : G .base) → I s → J s)
  : FamMap (DecAt n G I) (DecAt n G J)
  ≔ (
  base ≔ s ↦ (s .fst, param_map_n n G I J f (s .fst) (s .snd)),
  fibre ≔ s z ↦ z)

{` If a map factors through changed parameters at depth zero, its full
boundary action also factors through those parameters at every depth.
Equality is proved by induction on the internal dimension, not by
function extensionality or reconstruction of a codata value. `}
def dec_factor_n (n : Dim) (G H K : Family) (I J : G .base → Type)
  (m : FamMap (DecoratedFamily G I) H) (v : FamMap H K)
  (f : (s : G .base) → I s → J s) (w : FamMap (DecoratedFamily G J) K)
  (p : eq (FamMap (DecoratedFamily G I) K)
         (map_compose (DecoratedFamily G I) H K m v)
         (map_compose (DecoratedFamily G I) (DecoratedFamily G J) K
            (dec_change zero. G I J f) w))
  : eq (FamMap (DecAt n G I) (boundary_n n K))
      (map_compose (DecAt n G I) (boundary_n n H) (boundary_n n K)
         (dec_apply_n n G H I m) (map_n n H K v))
      (map_compose (DecAt n G I) (DecAt n G J) (boundary_n n K)
         (dec_change n G I J f) (dec_apply_n n G K J w))
  ≔ match n [
| zero. ↦ p
| suc. k ↦
    let U ≔ DecAt k G I in
    let V ≔ boundary_n k K in
    let L ≔ FamMap U V in
    let R ≔ FamMap (DecAt (suc. k) G I) (boundary_family V) in
    let F : L → R
      ≔ a ↦
        map_compose (DecAt (suc. k) G I) (boundary_family U)
          (boundary_family V)
          (dec_step (boundary_n k G) (ParameterAt k G I))
          (map_boundary U V a) in
    outer.ap L R F
      (map_compose U (boundary_n k H) V (dec_apply_n k G H I m)
         (map_n k H K v))
      (map_compose U (DecAt k G J) V (dec_change k G I J f)
         (dec_apply_n k G K J w)) (dec_factor_n k G H K I J m v f w p)]

{` A direct evaluator is itself a forward map at every depth. The
fibre is not recovered from its projection. `}
def dec_eval (n : Dim) (G H : Family) (I : G .base → Type)
  (m : FamMap (DecoratedFamily G I) H) (r : (boundary_n n G) .base)
  (p : ParameterAt n G I r)
  : (boundary_n n H) .base
  ≔ dec_apply_n n G H I m .base (r, p)
