import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/boundary_axes"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/parameter_factor"
import "../boundary/direct_fresh_axes"
import "../boundary/direct_fresh_parameters"
import "../boundary/existing_axis_seeds"
import "indexed_observation_clauses"
import "guarded_clause_machine"
import "guarded_machine_faces"

{` A remaining face of an arbitrary marked cell. The cell can
be a fresh degeneration or a selected existing axis. Its two
endpoint states and their bridge are restricted together. `}
def marked_cell_low (n : Dim) (G : Family)
  (x : Cell ((boundary_n (suc. n) G) .base))
  : Cell ((boundary_n n G) .base)
  ≔ (lo ≔ x .lo .s0, hi ≔ x .hi .s0, mid ≔ x .mid .s0)

def marked_cell_low_witness (n : Dim) (G : Family)
  (x : Cell ((boundary_n (suc. n) G) .base))
  : (CompleteFamily (boundary_n n G)) .fibre (marked_cell_low n G x)
  ≔ (x .lo .z0, (x .hi .z0, x .mid .z0))

def marked_cell_low_base_law (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (x : Cell ((boundary_n (suc. n) G) .base))
  (p : DirectFreshParam (suc. n) G I x)
  : eq ((boundary_n n H) .base)
      (direct_fresh_param_boundary (suc. n) G H I m x p .s0)
      (direct_fresh_param_boundary n G H I m (marked_cell_low n G x)
         (p .fst))
  ≔ rfl.

def marked_cell_low_witness_law (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (x : Cell ((boundary_n (suc. n) G) .base))
  (p : DirectFreshParam (suc. n) G I x)
  : eq
      ((boundary_n n H) .fibre
         (direct_fresh_param_boundary n G H I m (marked_cell_low n G x)
            (p .fst)))
      (direct_fresh_param_boundary (suc. n) G H I m x p .z0)
      ((dec_apply_n n (CompleteFamily G) H I m) .fibre
         (direct_interchange n G .base (marked_cell_low n G x), p .fst)
         (direct_interchange n G
          .fibre (marked_cell_low n G x) (marked_cell_low_witness n G x)))
  ≔ rfl.

{` Select any bounded existing axis, then restrict a remaining
outer face. The projected input is retained. `}
def existing_clause_low_crossing (n : Dim)
  (i : ExistingAxis (suc. (suc. n))) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n (suc. (suc. n)) G) .base)
  (p : ClauseParameter (suc. (suc. n)) (axis_existing. (suc. n) i) G I r)
  : let x ≔ clause_cell (suc. (suc. n)) (axis_existing. (suc. n) i) G r in
    eq
      ((boundary_n n H) .fibre
         (direct_fresh_param_boundary n G H I m (marked_cell_low n G x)
            (p .fst)))
      (clause_base (suc. (suc. n)) (axis_existing. (suc. n) i) G H I m r p
         .z0)
      ((dec_apply_n n (CompleteFamily G) H I m) .fibre
         (direct_interchange n G .base (marked_cell_low n G x), p .fst)
         (direct_interchange n G
          .fibre (marked_cell_low n G x) (marked_cell_low_witness n G x)))
  ≔ rfl.

def marked_cell_high (n : Dim) (G : Family)
  (x : Cell ((boundary_n (suc. n) G) .base))
  : Cell ((boundary_n n G) .base)
  ≔ (lo ≔ x .lo .s1, hi ≔ x .hi .s1, mid ≔ x .mid .s1)

def marked_cell_high_witness (n : Dim) (G : Family)
  (x : Cell ((boundary_n (suc. n) G) .base))
  : (CompleteFamily (boundary_n n G)) .fibre (marked_cell_high n G x)
  ≔ (x .lo .z1, (x .hi .z1, x .mid .z1))

def marked_cell_high_base_law (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (x : Cell ((boundary_n (suc. n) G) .base))
  (p : DirectFreshParam (suc. n) G I x)
  : eq ((boundary_n n H) .base)
      (direct_fresh_param_boundary (suc. n) G H I m x p .s1)
      (direct_fresh_param_boundary n G H I m (marked_cell_high n G x)
         (p .snd .fst))
  ≔ rfl.

def marked_cell_high_witness_law (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (x : Cell ((boundary_n (suc. n) G) .base))
  (p : DirectFreshParam (suc. n) G I x)
  : eq
      ((boundary_n n H) .fibre
         (direct_fresh_param_boundary n G H I m (marked_cell_high n G x)
            (p .snd .fst)))
      (direct_fresh_param_boundary (suc. n) G H I m x p .z1)
      ((dec_apply_n n (CompleteFamily G) H I m) .fibre
         (direct_interchange n G .base (marked_cell_high n G x),
          p .snd .fst)
         (direct_interchange n G
          .fibre (marked_cell_high n G x) (marked_cell_high_witness n G x)))
  ≔ rfl.

{` Select any bounded existing axis, then restrict a remaining
outer face. The projected input is retained. `}
def existing_clause_high_crossing (n : Dim)
  (i : ExistingAxis (suc. (suc. n))) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n (suc. (suc. n)) G) .base)
  (p : ClauseParameter (suc. (suc. n)) (axis_existing. (suc. n) i) G I r)
  : let x ≔ clause_cell (suc. (suc. n)) (axis_existing. (suc. n) i) G r in
    eq
      ((boundary_n n H) .fibre
         (direct_fresh_param_boundary n G H I m (marked_cell_high n G x)
            (p .snd .fst)))
      (clause_base (suc. (suc. n)) (axis_existing. (suc. n) i) G H I m r p
         .z1)
      ((dec_apply_n n (CompleteFamily G) H I m) .fibre
         (direct_interchange n G .base (marked_cell_high n G x),
          p .snd .fst)
         (direct_interchange n G
          .fibre (marked_cell_high n G x) (marked_cell_high_witness n G x)))
  ≔ rfl.

{` The outer numeric selector is extensionally the identity
as a map, by inspecting only the dimension. No function
extensionality is used; each constructor branch converts. `}
def existing_outer_identity (n : Dim) (G : Family)
  : let W ≔ boundary_n (suc. n) G in
    eq (FamMap W W) (existing_axis_in n zero. G)
      (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  ≔ match n [ zero. ↦ rfl. | suc. k ↦ rfl. ]

{` Intersections of the outer two adjacent given faces.
Swapping the boundary permutes their order without selecting
any new witness. These tests do not need a square interior. `}
def machine_intersection_low_low (n : Dim) (G : Family)
  (r : (boundary_n (suc. (suc. n)) G) .base)
  : eq (ClauseMachine G (n ≔ n, s ≔ r .s0 .s0))
      (machine_outer_face n G (r .s0) face_low.
         (machine_outer_face (suc. n) G r face_low. machine_canonical.))
      (machine_outer_face n G (swap_boundary_base (boundary_n n G) r .s0)
         face_low.
         (machine_outer_face (suc. n) G
            (swap_boundary_base (boundary_n n G) r) face_low.
            machine_canonical.))
  ≔ rfl.

def machine_intersection_low_high (n : Dim) (G : Family)
  (r : (boundary_n (suc. (suc. n)) G) .base)
  : eq (ClauseMachine G (n ≔ n, s ≔ r .s0 .s1))
      (machine_outer_face n G (r .s0) face_high.
         (machine_outer_face (suc. n) G r face_low. machine_canonical.))
      (machine_outer_face n G (swap_boundary_base (boundary_n n G) r .s1)
         face_low.
         (machine_outer_face (suc. n) G
            (swap_boundary_base (boundary_n n G) r) face_high.
            machine_canonical.))
  ≔ rfl.

def machine_intersection_high_low (n : Dim) (G : Family)
  (r : (boundary_n (suc. (suc. n)) G) .base)
  : eq (ClauseMachine G (n ≔ n, s ≔ r .s1 .s0))
      (machine_outer_face n G (r .s1) face_low.
         (machine_outer_face (suc. n) G r face_high. machine_canonical.))
      (machine_outer_face n G (swap_boundary_base (boundary_n n G) r .s0)
         face_high.
         (machine_outer_face (suc. n) G
            (swap_boundary_base (boundary_n n G) r) face_low.
            machine_canonical.))
  ≔ rfl.

def machine_intersection_high_high (n : Dim) (G : Family)
  (r : (boundary_n (suc. (suc. n)) G) .base)
  : eq (ClauseMachine G (n ≔ n, s ≔ r .s1 .s1))
      (machine_outer_face n G (r .s1) face_high.
         (machine_outer_face (suc. n) G r face_high. machine_canonical.))
      (machine_outer_face n G (swap_boundary_base (boundary_n n G) r .s1)
         face_high.
         (machine_outer_face (suc. n) G
            (swap_boundary_base (boundary_n n G) r) face_high.
            machine_canonical.))
  ≔ rfl.

