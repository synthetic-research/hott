import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/boundary_axes"
import "../comparison/comparison_tower"
import "../comparison/observation_families"
import "../comparison/forward"
import "../comparison/backward"
import "../examples/forward_direction_fill"
import "../examples/backward_direction_fill"

{` Rotate before selecting the distinguished direction. These are
projected successors, not a reconstruction of the full filler. `}
def ForwardRotatedProjection (k n : Dim)
  (r : (boundary_n (suc. n) ForwardFamily) .base)
  : Type
  ≔ ForwardProjection n (rotations k n ForwardFamily .base r)

def BackwardRotatedProjection (k n : Dim)
  (r : (boundary_n (suc. n) BackwardFamily) .base)
  : Type
  ≔ BackwardProjection n (rotations k n BackwardFamily .base r)

def forward_rotated_projection (k n : Dim)
  (r : (boundary_n (suc. n) ForwardFamily) .base)
  (z : (boundary_n (suc. n) ForwardFamily) .fibre r)
  : ForwardRotatedProjection k n r
  ≔
  let u ≔ rotations k n ForwardFamily in
  forward_projection n (u .base r) (u .fibre r .fro z)

def backward_rotated_projection (k n : Dim)
  (r : (boundary_n (suc. n) BackwardFamily) .base)
  (z : (boundary_n (suc. n) BackwardFamily) .fibre r)
  : BackwardRotatedProjection k n r
  ≔
  let u ≔ rotations k n BackwardFamily in
  backward_projection n (u .base r) (u .fibre r .fro z)

def forward_rotated_successor (k n : Dim) (f : FillAt n ForwardFamily)
  (r : (boundary_n (suc. n) ForwardFamily) .base)
  : ForwardRotatedProjection k n r
  ≔ forward_projected_successor n f (rotations k n ForwardFamily .base r)

def backward_rotated_successor (k n : Dim) (f : FillAt n BackwardFamily)
  (r : (boundary_n (suc. n) BackwardFamily) .base)
  : BackwardRotatedProjection k n r
  ≔ backward_projected_successor n f (rotations k n BackwardFamily .base r)

def projection_forward_square
  (r : BoundaryBase (boundary_family ForwardFamily))
  : ForwardSquareState
  ≔ (
  r0 ≔ forward_boundary_of_base (r .s0),
  r1 ≔ forward_boundary_of_base (r .s1),
  r2 ≔ rel forward_boundary_of_base (r .s2),
  z0 ≔ r .z0,
  z1 ≔ r .z1)

def projection_backward_square
  (r : BoundaryBase (boundary_family BackwardFamily))
  : BackwardSquareState
  ≔ (
  r0 ≔ backward_boundary_of_base (r .s0),
  r1 ≔ backward_boundary_of_base (r .s1),
  r2 ≔ rel backward_boundary_of_base (r .s2),
  z0 ≔ r .z0,
  z1 ≔ r .z1)

{` At dimension two, both projection types recover the original
directional package types by conversion. No equality between the
chosen fillers of the old and new algorithms is asserted. `}
def forward_square_projection_type
  (q : BoundaryBase (boundary_family ForwardFamily))
  : eq Type (ForwardProjection (suc. zero.) q)
      (let r ≔ projection_forward_square q in
       Br ForwardObservations (r .r2)
         (forward_observations (r .r0) (r .z0))
         (forward_observations (r .r1) (r .z1)))
  ≔ rfl.

def backward_square_projection_type
  (q : BoundaryBase (boundary_family BackwardFamily))
  : eq Type (BackwardProjection (suc. zero.) q)
      (let r ≔ projection_backward_square q in
       Br BackwardObservations (r .r2)
         (backward_observations (r .r0) (r .z0))
         (backward_observations (r .r1) (r .z1)))
  ≔ rfl.

def forward_square_rotated_type
  (q : BoundaryBase (boundary_family ForwardFamily))
  : eq Type (ForwardRotatedProjection (suc. zero.) (suc. zero.) q)
      (let r ≔ forward_swap_square (projection_forward_square q) in
       Br ForwardObservations (r .r2)
         (forward_observations (r .r0) (r .z0))
         (forward_observations (r .r1) (r .z1)))
  ≔ rfl.

def backward_square_rotated_type
  (q : BoundaryBase (boundary_family BackwardFamily))
  : eq Type (BackwardRotatedProjection (suc. zero.) (suc. zero.) q)
      (let r ≔ backward_swap_square (projection_backward_square q) in
       Br BackwardObservations (r .r2)
         (backward_observations (r .r0) (r .z0))
         (backward_observations (r .r1) (r .z1)))
  ≔ rfl.
