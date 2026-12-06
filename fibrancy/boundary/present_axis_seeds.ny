import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "boundary_axes"
import "fresh_boundary"
import "boundary_decoration"
import "parameter_factor"
import "endpoint_axes"
import "direct_fresh_axes"
import "direct_fresh_parameters"

{` Move a chosen present direction to the outside, preserving the order
of all other directions. Zero denotes the outermost direction. On
a boundary of dimension suc n, indices zero through n select all
directions; greater indices saturate at the innermost direction.
These direct maps act on the complete prescribed boundary and fibre. `}
def present_axis_in (n k : Dim) (G : Family)
  : FamMap (boundary_n (suc. n) G) (boundary_n (suc. n) G)
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. m ↦ match k [
  | zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  | suc. j ↦
      let U ≔ boundary_n m G in
      let V ≔ boundary_family U in
      let W ≔ boundary_family V in
      map_compose W W W
        (map_boundary V V (present_axis_in m j G)) (endpoint_exchange U)]]

def present_axis_out (n k : Dim) (G : Family)
  : FamMap (boundary_n (suc. n) G) (boundary_n (suc. n) G)
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. m ↦ match k [
  | zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  | suc. j ↦
      let U ≔ boundary_n m G in
      let V ≔ boundary_family U in
      let W ≔ boundary_family V in
      map_compose W W W (endpoint_exchange U)
        (map_boundary V V (present_axis_out m j G))]]

def present_axis_round (n k : Dim) (G : Family)
  : let W ≔ boundary_n (suc. n) G in
    eq (FamMap W W)
      (map_compose W W W (present_axis_in n k G)
         (present_axis_out n k G)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  ≔ match n [
| zero. ↦ rfl.
| suc. m ↦ match k [
  | zero. ↦ rfl.
  | suc. j ↦
      let V ≔ boundary_n (suc. m) G in
      let W ≔ boundary_family V in
      outer.ap (FamMap V V) (FamMap W W) (map_boundary V V)
        (map_compose V V V (present_axis_in m j G)
           (present_axis_out m j G)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
        (present_axis_round m j G)]]

def present_axis_round_back (n k : Dim) (G : Family)
  : let W ≔ boundary_n (suc. n) G in
    eq (FamMap W W)
      (map_compose W W W (present_axis_out n k G)
         (present_axis_in n k G)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  ≔ match n [
| zero. ↦ rfl.
| suc. m ↦ match k [
  | zero. ↦ rfl.
  | suc. j ↦
      let U ≔ boundary_n m G in
      let V ≔ boundary_family U in
      let W ≔ boundary_family V in
      let e ≔ endpoint_exchange U in
      outer.ap (FamMap V V) (FamMap W W)
        (h ↦ map_compose W W W e
          (map_compose W W W (map_boundary V V h) e))
        (map_compose V V V (present_axis_out m j G)
           (present_axis_in m j G)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
        (present_axis_round_back m j G)]]

{` A present observation is over the exact projected base of the
chosen axis. Its specification does not use the two endpoint
witnesses on that axis; the other supplied faces remain in the
boundary states. `}
def present_cell (n k : Dim) (G : Family)
  (q : (boundary_n (suc. n) G) .base)
  : Cell ((boundary_n n G) .base)
  ≔
  let r ≔ present_axis_in n k G .base q in
  (lo ≔ r .s0, hi ≔ r .s1, mid ≔ r .s2)

def present_cell_seed (n k : Dim) (G : Family) (f : FillAt n G)
  (q : (boundary_n (suc. n) G) .base)
  : (CompleteFamily (boundary_n n G)) .fibre (present_cell n k G q)
  ≔
  let x ≔ present_cell n k G q in
  (f (x .lo), (f (x .hi), rel f (x .mid)))

def present_cell_actual (n k : Dim) (G : Family)
  (q : (boundary_n (suc. n) G) .base)
  (z : (boundary_n (suc. n) G) .fibre q)
  : (CompleteFamily (boundary_n n G)) .fibre (present_cell n k G q)
  ≔
  let u ≔ present_axis_in n k G in
  let r ≔ u .base q in
  (r .z0, (r .z1, u .fibre q z))

def PresentObservation (n k : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H)
  (q : (boundary_n (suc. n) G) .base)
  : Type
  ≔ (boundary_n n H) .fibre
      (direct_fresh_boundary n G H m (present_cell n k G q))

def present_observe_cell (n k : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H)
  (q : (boundary_n (suc. n) G) .base)
  (z : (CompleteFamily (boundary_n n G)) .fibre (present_cell n k G q))
  : PresentObservation n k G H m q
  ≔
  let x ≔ present_cell n k G q in
  let u ≔ direct_interchange n G in
  (map_n n (CompleteFamily G) H m) .fibre (u .base x) (u .fibre x z)

def present_observation_seed (n k : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H) (f : FillAt n G)
  (q : (boundary_n (suc. n) G) .base)
  : PresentObservation n k G H m q
  ≔ present_observe_cell n k G H m q (present_cell_seed n k G f q)

def present_observation_actual (n k : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H)
  (q : (boundary_n (suc. n) G) .base)
  (z : (boundary_n (suc. n) G) .fibre q)
  : PresentObservation n k G H m q
  ≔ present_observe_cell n k G H m q (present_cell_actual n k G q z)

{` The identity method has independent complete parameter grids.
Apply the actual decorated child map to the entire seed cell.
In particular this is not a vertexwise selection of child witnesses. `}
def PresentChild (n k : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (q : (boundary_n (suc. n) G) .base)
  (p : DirectFreshParam n G I (present_cell n k G q))
  : Type
  ≔ (boundary_n n H) .fibre
      (direct_fresh_param_boundary n G H I m (present_cell n k G q) p)

def present_child_observe_cell (n k : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (q : (boundary_n (suc. n) G) .base)
  (p : DirectFreshParam n G I (present_cell n k G q))
  (z : (CompleteFamily (boundary_n n G)) .fibre (present_cell n k G q))
  : PresentChild n k G H I m q p
  ≔
  let x ≔ present_cell n k G q in
  let u ≔ direct_interchange n G in
  (dec_apply_n n (CompleteFamily G) H I m) .fibre (u .base x, p)
    (u .fibre x z)

def present_child_seed (n k : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (f : FillAt n G) (q : (boundary_n (suc. n) G) .base)
  (p : DirectFreshParam n G I (present_cell n k G q))
  : PresentChild n k G H I m q p
  ≔ present_child_observe_cell n k G H I m q p
      (present_cell_seed n k G f q)

def present_child_actual (n k : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (q : (boundary_n (suc. n) G) .base)
  (p : DirectFreshParam n G I (present_cell n k G q))
  (z : (boundary_n (suc. n) G) .fibre q)
  : PresentChild n k G H I m q p
  ≔ present_child_observe_cell n k G H I m q p
      (present_cell_actual n k G q z)

{` At cube dimension the selected axes reduce to the exact adjacent
swaps used in the finite native comatches. `}
def present_cube_middle (G : Family)
  (q : (boundary_n (suc. (suc. (suc. zero.))) G) .base)
  : eq ((boundary_n (suc. (suc. (suc. zero.))) G) .base)
      (present_axis_in (suc. (suc. zero.)) (suc. zero.) G .base q)
      (swap_boundary_base (boundary_family G) q)
  ≔ rfl.

def present_cube_inner (G : Family)
  (q : (boundary_n (suc. (suc. (suc. zero.))) G) .base)
  : eq ((boundary_n (suc. (suc. (suc. zero.))) G) .base)
      (present_axis_in (suc. (suc. zero.)) (suc. (suc. zero.)) G .base q)
      (swap_boundary_base (boundary_family G)
         (map_boundary (boundary_n (suc. (suc. zero.)) G)
            (boundary_n (suc. (suc. zero.)) G) (endpoint_exchange G) .base q))
  ≔ rfl.
