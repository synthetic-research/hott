import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/direct_fresh_axes"
import "../boundary/direct_fresh_parameters"
import "../boundary/existing_axis_seeds"
import "observation_families"
import "local_tuple_agreement"
import "mixed_observation_requests"
import "indexed_observation_clauses"
import "guarded_clause_machine"

{` A given face is selected from the boundary itself, not from an
invented interior or the higher action of the canonical constructor. `}
def MachineFace : Type ≔ data [ face_low. | face_high. ]

def machine_outer_face_state (n : Dim) (G : Family)
  (r : (boundary_n (suc. n) G) .base) (side : MachineFace)
  : TowerBase G
  ≔ match side [
| face_low. ↦ (n ≔ n, s ≔ r .s0)
| face_high. ↦ (n ≔ n, s ≔ r .s1)]

def machine_outer_face_witness (n : Dim) (G : Family)
  (r : (boundary_n (suc. n) G) .base) (side : MachineFace)
  : TowerFibre G (machine_outer_face_state n G r side)
  ≔ match side [ face_low. ↦ r .z0 | face_high. ↦ r .z1 ]

def machine_face_state (n : Dim) (i : ExistingAxis (suc. n)) (G : Family)
  (r : (boundary_n (suc. n) G) .base) (side : MachineFace)
  : TowerBase G
  ≔ machine_outer_face_state n G
      (existing_axis_in n (existing_axis_number (suc. n) i) G .base r) side

def machine_face_witness (n : Dim) (i : ExistingAxis (suc. n)) (G : Family)
  (r : (boundary_n (suc. n) G) .base) (side : MachineFace)
  : TowerFibre G (machine_face_state n i G r side)
  ≔ machine_outer_face_witness n G
      (existing_axis_in n (existing_axis_number (suc. n) i) G .base r) side

def machine_face (n : Dim) (i : ExistingAxis (suc. n)) (G : Family)
  (r : (boundary_n (suc. n) G) .base) (side : MachineFace)
  (x : ClauseMachine G (n ≔ suc. n, s ≔ r))
  : ClauseMachine G (machine_face_state n i G r side)
  ≔ machine_witness. (machine_face_witness n i G r side)

def machine_face_modes_agree (n : Dim) (i : ExistingAxis (suc. n))
  (G : Family) (r : (boundary_n (suc. n) G) .base) (side : MachineFace)
  (w : (boundary_n (suc. n) G) .fibre r)
  : eq (ClauseMachine G (machine_face_state n i G r side))
      (machine_face n i G r side machine_canonical.)
      (machine_face n i G r side (machine_witness. w))
  ≔ rfl.

{` The outer-face version avoids relying on the neutrality of
existing_axis_in n zero at a variable n. `}
def machine_outer_face (n : Dim) (G : Family)
  (r : (boundary_n (suc. n) G) .base) (side : MachineFace)
  (x : ClauseMachine G (n ≔ suc. n, s ≔ r))
  : ClauseMachine G (machine_outer_face_state n G r side)
  ≔ machine_witness. (machine_outer_face_witness n G r side)

{` Restrict a fresh request along an outer remaining face.
The parameter is a complete grid; its endpoint is the
corresponding parameter, not a fresh selection. `}

def fresh_clause_low_base (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n (suc. n) G) .base)
  (p : ClauseParameter (suc. n) (axis_fresh. (suc. n)) G I r)
  : eq ((boundary_n n H) .base)
      (clause_base (suc. n) (axis_fresh. (suc. n)) G H I m r p .s0)
      (clause_base n (axis_fresh. n) G H I m (r .s0) (p .fst))
  ≔ rfl.

def fresh_clause_low_witness (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n (suc. n) G) .base)
  (p : ClauseParameter (suc. n) (axis_fresh. (suc. n)) G I r)
  : eq
      ((boundary_n n H) .fibre
         (clause_base n (axis_fresh. n) G H I m (r .s0) (p .fst)))
      (clause_base (suc. n) (axis_fresh. (suc. n)) G H I m r p .z0)
      (clause_value n (axis_fresh. n) G H I m (r .s0) (p .fst) (r .z0))
  ≔ rfl.

def machine_fresh_low_crossing (n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (r : (boundary_n (suc. n) G) .base)
  (p : ClauseParameter (suc. n) (axis_fresh. (suc. n)) G I r)
  (x : ClauseMachine G (n ≔ suc. n, s ≔ r))
  : eq
      (ClauseMachine G
         (clause_child_state n (axis_fresh. n) G I m (r .s0) (p .fst)))
      (machine_outer_face n G
         (clause_base (suc. n) (axis_fresh. (suc. n)) G G I m r p)
         face_low.
         (machine_child G I m (n ≔ suc. n, s ≔ r) x (axis_fresh. (suc. n))
            p))
      (machine_child G I m (n ≔ n, s ≔ r .s0)
         (machine_outer_face n G r face_low. x) (axis_fresh. n) (p .fst))
  ≔ rfl.

def fresh_clause_high_base (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n (suc. n) G) .base)
  (p : ClauseParameter (suc. n) (axis_fresh. (suc. n)) G I r)
  : eq ((boundary_n n H) .base)
      (clause_base (suc. n) (axis_fresh. (suc. n)) G H I m r p .s1)
      (clause_base n (axis_fresh. n) G H I m (r .s1) (p .snd .fst))
  ≔ rfl.

def fresh_clause_high_witness (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n (suc. n) G) .base)
  (p : ClauseParameter (suc. n) (axis_fresh. (suc. n)) G I r)
  : eq
      ((boundary_n n H) .fibre
         (clause_base n (axis_fresh. n) G H I m (r .s1) (p .snd .fst)))
      (clause_base (suc. n) (axis_fresh. (suc. n)) G H I m r p .z1)
      (clause_value n (axis_fresh. n) G H I m (r .s1) (p .snd .fst) (r .z1))
  ≔ rfl.

def machine_fresh_high_crossing (n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (r : (boundary_n (suc. n) G) .base)
  (p : ClauseParameter (suc. n) (axis_fresh. (suc. n)) G I r)
  (x : ClauseMachine G (n ≔ suc. n, s ≔ r))
  : eq
      (ClauseMachine G
         (clause_child_state n (axis_fresh. n) G I m (r .s1) (p .snd .fst)))
      (machine_outer_face n G
         (clause_base (suc. n) (axis_fresh. (suc. n)) G G I m r p)
         face_high.
         (machine_child G I m (n ≔ suc. n, s ≔ r) x (axis_fresh. (suc. n))
            p))
      (machine_child G I m (n ≔ n, s ≔ r .s1)
         (machine_outer_face n G r face_high. x) (axis_fresh. n)
         (p .snd .fst))
  ≔ rfl.
