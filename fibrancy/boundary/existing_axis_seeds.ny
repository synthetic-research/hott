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

{` Move a chosen existing direction to the outside, preserving the order
of all other directions. Zero denotes the outermost direction. On
a boundary of dimension suc n, indices zero through n select all
directions; greater indices saturate at the innermost direction.
These direct maps act on the complete given boundary and fibre. `}
def existing_axis_in (n k : Dim) (G : Family)
  : FamMap (boundary_n (suc. n) G) (boundary_n (suc. n) G)
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. m ↦ match k [
  | zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  | suc. j ↦
      let U ≔ boundary_n m G in
      let V ≔ boundary_family U in
      let W ≔ boundary_family V in
      map_compose W W W (map_boundary V V (existing_axis_in m j G))
        (endpoint_exchange U)]]

def existing_axis_out (n k : Dim) (G : Family)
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
        (map_boundary V V (existing_axis_out m j G))]]

def existing_axis_round (n k : Dim) (G : Family)
  : let W ≔ boundary_n (suc. n) G in
    eq (FamMap W W)
      (map_compose W W W (existing_axis_in n k G) (existing_axis_out n k G))
      (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  ≔ match n [
| zero. ↦ rfl.
| suc. m ↦ match k [
  | zero. ↦ rfl.
  | suc. j ↦
      let V ≔ boundary_n (suc. m) G in
      let W ≔ boundary_family V in
      outer.ap (FamMap V V) (FamMap W W) (map_boundary V V)
        (map_compose V V V (existing_axis_in m j G)
           (existing_axis_out m j G)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
        (existing_axis_round m j G)]]

def existing_axis_round_back (n k : Dim) (G : Family)
  : let W ≔ boundary_n (suc. n) G in
    eq (FamMap W W)
      (map_compose W W W (existing_axis_out n k G) (existing_axis_in n k G))
      (base ≔ s ↦ s, fibre ≔ s z ↦ z)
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
        (h ↦ map_compose W W W e (map_compose W W W (map_boundary V V h) e))
        (map_compose V V V (existing_axis_out m j G)
           (existing_axis_in m j G)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
        (existing_axis_round_back m j G)]]

{` An existing-axis observation is over the exact projected base of the
chosen axis. Its specification does not use the two endpoint
witnesses on that axis; the other supplied faces remain in the
boundary states. `}
def existing_cell (n k : Dim) (G : Family)
  (q : (boundary_n (suc. n) G) .base)
  : Cell ((boundary_n n G) .base)
  ≔
  let r ≔ existing_axis_in n k G .base q in
  (lo ≔ r .s0, hi ≔ r .s1, mid ≔ r .s2)

def existing_cell_seed (n k : Dim) (G : Family) (f : FillAt n G)
  (q : (boundary_n (suc. n) G) .base)
  : (CompleteFamily (boundary_n n G)) .fibre (existing_cell n k G q)
  ≔
  let x ≔ existing_cell n k G q in
  (f (x .lo), (f (x .hi), rel f (x .mid)))

def existing_cell_witness (n k : Dim) (G : Family)
  (q : (boundary_n (suc. n) G) .base)
  (z : (boundary_n (suc. n) G) .fibre q)
  : (CompleteFamily (boundary_n n G)) .fibre (existing_cell n k G q)
  ≔
  let u ≔ existing_axis_in n k G in
  let r ≔ u .base q in
  (r .z0, (r .z1, u .fibre q z))

def ExistingObservation (n k : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H) (q : (boundary_n (suc. n) G) .base)
  : Type
  ≔ (boundary_n n H) .fibre
      (direct_fresh_boundary n G H m (existing_cell n k G q))

def existing_observe_cell (n k : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H) (q : (boundary_n (suc. n) G) .base)
  (z : (CompleteFamily (boundary_n n G)) .fibre (existing_cell n k G q))
  : ExistingObservation n k G H m q
  ≔
  let x ≔ existing_cell n k G q in
  let u ≔ direct_interchange n G in
  (map_n n (CompleteFamily G) H m) .fibre (u .base x) (u .fibre x z)

def existing_observation_seed (n k : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H) (f : FillAt n G)
  (q : (boundary_n (suc. n) G) .base)
  : ExistingObservation n k G H m q
  ≔ existing_observe_cell n k G H m q (existing_cell_seed n k G f q)

def existing_observation_witness (n k : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H) (q : (boundary_n (suc. n) G) .base)
  (z : (boundary_n (suc. n) G) .fibre q)
  : ExistingObservation n k G H m q
  ≔ existing_observe_cell n k G H m q (existing_cell_witness n k G q z)

{` The identity method has independent complete parameter grids.
Apply the decorated child map to the entire seed cell.
In particular this is not a vertexwise selection of child witnesses. `}
def ExistingChild (n k : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (q : (boundary_n (suc. n) G) .base)
  (p : DirectFreshParam n G I (existing_cell n k G q))
  : Type
  ≔ (boundary_n n H) .fibre
      (direct_fresh_param_boundary n G H I m (existing_cell n k G q) p)

def existing_child_observe_cell (n k : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (q : (boundary_n (suc. n) G) .base)
  (p : DirectFreshParam n G I (existing_cell n k G q))
  (z : (CompleteFamily (boundary_n n G)) .fibre (existing_cell n k G q))
  : ExistingChild n k G H I m q p
  ≔
  let x ≔ existing_cell n k G q in
  let u ≔ direct_interchange n G in
  (dec_apply_n n (CompleteFamily G) H I m) .fibre (u .base x, p)
    (u .fibre x z)

def existing_child_seed (n k : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H) (f : FillAt n G)
  (q : (boundary_n (suc. n) G) .base)
  (p : DirectFreshParam n G I (existing_cell n k G q))
  : ExistingChild n k G H I m q p
  ≔ existing_child_observe_cell n k G H I m q p
      (existing_cell_seed n k G f q)

def existing_child_witness (n k : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (q : (boundary_n (suc. n) G) .base)
  (p : DirectFreshParam n G I (existing_cell n k G q))
  (z : (boundary_n (suc. n) G) .fibre q)
  : ExistingChild n k G H I m q p
  ≔ existing_child_observe_cell n k G H I m q p
      (existing_cell_witness n k G q z)

{` At cube dimension the selected axes reduce to the exact adjacent
swaps used in the finite native comatches. `}
def existing_cube_middle (G : Family)
  (q : (boundary_n (suc. (suc. (suc. zero.))) G) .base)
  : eq ((boundary_n (suc. (suc. (suc. zero.))) G) .base)
      (existing_axis_in (suc. (suc. zero.)) (suc. zero.) G .base q)
      (swap_boundary_base (boundary_family G) q)
  ≔ rfl.

def existing_cube_inner (G : Family)
  (q : (boundary_n (suc. (suc. (suc. zero.))) G) .base)
  : eq ((boundary_n (suc. (suc. (suc. zero.))) G) .base)
      (existing_axis_in (suc. (suc. zero.)) (suc. (suc. zero.)) G .base q)
      (swap_boundary_base (boundary_family G)
         (map_boundary (boundary_n (suc. (suc. zero.)) G)
              (boundary_n (suc. (suc. zero.)) G) (endpoint_exchange G)
          .base q))
  ≔ rfl.
