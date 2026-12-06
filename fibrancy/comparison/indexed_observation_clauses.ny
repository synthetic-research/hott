import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/parameter_factor"
import "../boundary/direct_fresh_axes"
import "../boundary/direct_fresh_parameters"
import "../boundary/existing_axis_seeds"
import "comparison_tower"
import "fresh_child_uniform"
import "fresh_local_uniform"
import "observation_families"
import "local_tuple_agreement"
import "mixed_observation_requests"

{` Exactly n existing axes, not an unbounded index which
silently saturates. There is no constructor at zero. `}
def ExistingAxis : Dim → Type ≔ data [
| axis_outer. (n : Dim) : ExistingAxis (suc. n)
| axis_inner. (n : Dim) (i : ExistingAxis n) : ExistingAxis (suc. n) ]

def existing_axis_number (n : Dim) (i : ExistingAxis n) : Dim ≔ match i [
| axis_outer. k ↦ zero.
| axis_inner. k j ↦ suc. (existing_axis_number k j)]

{` Every dimension has exactly one fresh mark in addition to
its bounded existing axes. The result dimension is part of
the typing of each operation. `}
def MarkedAxis : Dim → Type ≔ data [
| axis_fresh. (n : Dim) : MarkedAxis n
| axis_existing. (n : Dim) (i : ExistingAxis (suc. n))
  : MarkedAxis (suc. n) ]

def remaining_dimension (n : Dim) (mark : MarkedAxis n) : Dim
  ≔ match mark [ axis_fresh. k ↦ k | axis_existing. k i ↦ k ]

def clause_cell (n : Dim) (mark : MarkedAxis n) (G : Family)
  (r : (boundary_n n G) .base)
  : Cell ((boundary_n (remaining_dimension n mark) G) .base)
  ≔ match mark [
| axis_fresh. k ↦ (lo ≔ r, hi ≔ r, mid ≔ rel r)
| axis_existing. k i ↦
    existing_cell k (existing_axis_number (suc. k) i) G r]

def clause_witness_cell (n : Dim) (mark : MarkedAxis n) (G : Family)
  (r : (boundary_n n G) .base) (w : (boundary_n n G) .fibre r)
  : (CompleteFamily (boundary_n (remaining_dimension n mark) G)) .fibre
      (clause_cell n mark G r)
  ≔ match mark [
| axis_fresh. k ↦ (w, (w, rel w))
| axis_existing. k i ↦
    existing_cell_witness k (existing_axis_number (suc. k) i) G r w]

def ClauseParameter (n : Dim) (mark : MarkedAxis n) (G : Family)
  (I : (CompleteFamily G) .base → Type) (r : (boundary_n n G) .base)
  : Type
  ≔ DirectFreshParam (remaining_dimension n mark) G I
      (clause_cell n mark G r)

def clause_base (n : Dim) (mark : MarkedAxis n) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n n G) .base) (p : ClauseParameter n mark G I r)
  : (boundary_n (remaining_dimension n mark) H) .base
  ≔ direct_fresh_param_boundary (remaining_dimension n mark) G H I m
      (clause_cell n mark G r) p

def clause_value (n : Dim) (mark : MarkedAxis n) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n n G) .base) (p : ClauseParameter n mark G I r)
  (w : (boundary_n n G) .fibre r)
  : (boundary_n (remaining_dimension n mark) H) .fibre
      (clause_base n mark G H I m r p)
  ≔
  let d ≔ remaining_dimension n mark in
  let x ≔ clause_cell n mark G r in
  let u ≔ direct_interchange d G in
  (dec_apply_n d (CompleteFamily G) H I m) .fibre (u .base x, p)
    (u .fibre x (clause_witness_cell n mark G r w))

{` The table has no missing existing-axis slot, no out-of-range slot,
and exactly one fresh slot. A local answer is the entire
dependent observation/comparison tuple, not separately
chosen transport, lift and code. `}
def ClauseLocalTable (n : Dim) (G : Family)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (r : (boundary_n n G) .base)
  : Type
  ≔ (mark : MarkedAxis n)
    (p : ClauseParameter n mark G (RequestLocalInput G l) r)
    → (boundary_n (remaining_dimension n mark) LocalTupleFamily) .fibre
        (clause_base n mark G LocalTupleFamily (RequestLocalInput G l)
           (request_local_map G l) r p)

def canonical_clause_table (n : Dim) (G : Family)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (r : (boundary_n n G) .base)
  : ClauseLocalTable n G l r
  ≔ mark p ↦
    boundary_contraction_n (remaining_dimension n mark) LocalTupleFamily
      local_tuple_contr
      (clause_base n mark G LocalTupleFamily (RequestLocalInput G l)
         (request_local_map G l) r p) .centre

def witness_clause_table (n : Dim) (G : Family)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (r : (boundary_n n G) .base) (w : (boundary_n n G) .fibre r)
  : ClauseLocalTable n G l r
  ≔ mark p ↦
    clause_value n mark G LocalTupleFamily (RequestLocalInput G l)
      (request_local_map G l) r p w

{` Pointwise agreement only. Neither equality of the table
functions nor reconstruction of the native interior is claimed. `}
def clause_table_agrees (n : Dim) (G : Family)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (r : (boundary_n n G) .base) (w : (boundary_n n G) .fibre r)
  (mark : MarkedAxis n)
  (p : ClauseParameter n mark G (RequestLocalInput G l) r)
  : eq
      ((boundary_n (remaining_dimension n mark) LocalTupleFamily) .fibre
         (clause_base n mark G LocalTupleFamily (RequestLocalInput G l)
            (request_local_map G l) r p))
      (witness_clause_table n G l r w mark p)
      (canonical_clause_table n G l r mark p)
  ≔ boundary_contraction_n (remaining_dimension n mark) LocalTupleFamily
        local_tuple_contr
        (clause_base n mark G LocalTupleFamily (RequestLocalInput G l)
           (request_local_map G l) r p)
      .contract (witness_clause_table n G l r w mark p)

{` A child clause compiles to a new typed state, not an assumed
recursive value. Its boundary includes the projected
side witnesses and the whole dependent input grid. `}
def clause_child_state (n : Dim) (mark : MarkedAxis n) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (r : (boundary_n n G) .base) (p : ClauseParameter n mark G I r)
  : TowerBase G
  ≔ (n ≔ remaining_dimension n mark, s ≔ clause_base n mark G G I m r p)

def clause_child_witness (n : Dim) (mark : MarkedAxis n) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (r : (boundary_n n G) .base) (p : ClauseParameter n mark G I r)
  (w : (boundary_n n G) .fibre r)
  : TowerFibre G (clause_child_state n mark G I m r p)
  ≔ clause_value n mark G G I m r p w

{` An existing-axis child can be constructed from a genuinely lower
depth filler. No value at the current depth is assumed.
This does not construct the same-depth fresh child. `}
def clause_existing_child (n : Dim) (i : ExistingAxis (suc. n))
  (G : Family) (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G) (f : FillAt n G)
  (r : (boundary_n (suc. n) G) .base)
  (p : ClauseParameter (suc. n) (axis_existing. n i) G I r)
  : TowerFibre G
      (clause_child_state (suc. n) (axis_existing. n i) G I m r p)
  ≔ existing_child_seed n (existing_axis_number (suc. n) i) G G I m f r p

{` The outermost existing and fresh marks recover the earlier
request evaluator's base computation, without a transport. `}
def clause_fresh_base_law (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n n G) .base)
  (p : ClauseParameter n (axis_fresh. n) G I r)
  : eq ((boundary_n n H) .base) (clause_base n (axis_fresh. n) G H I m r p)
      (request_step_base request_fresh. n G H I m r p)
  ≔ rfl.

def clause_outer_base_law (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n (suc. n) G) .base)
  (p : ClauseParameter (suc. n) (axis_existing. n (axis_outer. n)) G I r)
  : eq ((boundary_n n H) .base)
      (clause_base (suc. n) (axis_existing. n (axis_outer. n)) G H I m r p)
      (request_step_base request_existing. n G H I m r p)
  ≔ rfl.

def forward_right_clause_table (n : Dim)
  (r : (boundary_n n ForwardFamily) .base)
  : ClauseLocalTable n ForwardFamily forward_cell_right r
  ≔ canonical_clause_table n ForwardFamily forward_cell_right r

def forward_left_clause_table (n : Dim)
  (r : (boundary_n n ForwardFamily) .base)
  : ClauseLocalTable n ForwardFamily forward_cell_left r
  ≔ canonical_clause_table n ForwardFamily forward_cell_left r

def backward_right_clause_table (n : Dim)
  (r : (boundary_n n BackwardFamily) .base)
  : ClauseLocalTable n BackwardFamily backward_cell_right r
  ≔ canonical_clause_table n BackwardFamily backward_cell_right r

def backward_left_clause_table (n : Dim)
  (r : (boundary_n n BackwardFamily) .base)
  : ClauseLocalTable n BackwardFamily backward_cell_left r
  ≔ canonical_clause_table n BackwardFamily backward_cell_left r
