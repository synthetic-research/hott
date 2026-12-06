import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"

{` Adjacent axis exchange on the entire arbitrary-boundary state. It
exchanges the supplied faces as well as the interior base bridge. `}
def swap_boundary_base (G : Family) (q : BoundaryBase (boundary_family G))
  : BoundaryBase (boundary_family G)
  ≔ (
  s0 ≔ (
    s0 ≔ q .s0 .s0,
    s1 ≔ q .s1 .s0,
    s2 ≔ q .s2 .s0,
    z0 ≔ q .s0 .z0,
    z1 ≔ q .s1 .z0),
  s1 ≔ (
    s0 ≔ q .s0 .s1,
    s1 ≔ q .s1 .s1,
    s2 ≔ q .s2 .s1,
    z0 ≔ q .s0 .z1,
    z1 ≔ q .s1 .z1),
  s2 ≔ (
    s0 ≔ q .s0 .s2,
    s1 ≔ q .s1 .s2,
    s2 ≔ sym (q .s2 .s2),
    z0 ≔ q .z0,
    z1 ≔ q .z1),
  z0 ≔ q .s2 .z0,
  z1 ≔ q .s2 .z1)

def swap_boundary_twice (G : Family) (q : BoundaryBase (boundary_family G))
  : eq (BoundaryBase (boundary_family G))
      (swap_boundary_base G (swap_boundary_base G q)) q
  ≔ rfl.

def swap_boundary_eqv (G : Family) (q : BoundaryBase (boundary_family G))
  : Eqv (BoundaryFibre (boundary_family G) (swap_boundary_base G q))
      (BoundaryFibre (boundary_family G) q)
  ≔ (
  to ≔ z ↦ sym z,
  fro ≔ z ↦ sym z,
  fro_to ≔ z ↦ rfl.,
  to_fro ≔ z ↦ rfl.,
  to_fro_to ≔ z ↦ rfl.)

def swap_rep (G : Family)
  : Rep (boundary_family (boundary_family G))
      (boundary_family (boundary_family G))
  ≔ (base ≔ swap_boundary_base G, fibre ≔ swap_boundary_eqv G)

{` Move the outermost dimension to the innermost position, by adjacent
exchanges. This recursion runs on the internal dimension index. `}
def rotate_rep (n : Dim) (G : Family)
  : Rep (boundary_n (suc. n) G) (boundary_n (suc. n) G)
  ≔ match n [
| zero. ↦ rep_id (boundary_family G)
| suc. k ↦
    let H ≔ boundary_n (suc. (suc. k)) G in
    rep_compose H H H (swap_rep (boundary_n k G))
      (rep_boundary (boundary_n (suc. k) G) (boundary_n (suc. k) G)
         (rotate_rep k G))]

def rotations (k n : Dim) (G : Family)
  : Rep (boundary_n (suc. n) G) (boundary_n (suc. n) G)
  ≔ match k [
| zero. ↦ rep_id (boundary_n (suc. n) G)
| suc. j ↦
    let H ≔ boundary_n (suc. n) G in
    rep_compose H H H (rotations j n G) (rotate_rep n G)]

{` The inverse map of every representation acts on the full filler;
rotations therefore do not need eta of projected observations. `}
def rotated_fill (k n : Dim) (G : Family) (f : FillAt (suc. n) G)
  : FillAt (suc. n) G
  ≔ pull_fill (boundary_n (suc. n) G) (boundary_n (suc. n) G)
      (rotations k n G) f
