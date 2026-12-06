import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/parameter_factor"
import "../boundary/compatible_sections"
import "comparison_tower"
import "fresh_child_uniform"
import "observation_families"
import "local_tuple_agreement"
import "recursive_tuple_trace"

{` Compute the terminal local tuple from its entire prescribed
boundary and actual trace parameters, without an interior witness. `}
def trace_tuple_centre (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  (r : (boundary_n (TraceDepth k n) G) .base)
  (p : TraceInput k n G I m l r)
  : (boundary_n n LocalTupleFamily) .fibre (trace_end k n G I m l r p)
  ≔
  let s ≔ trace_end k n G I m l r p in
  boundary_contraction_n n LocalTupleFamily local_tuple_contr s .centre

{` Agreement with the canonical answer, not equality of native
interiors or equality of functions on all requests. `}
def trace_tuple_centre_agrees (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  (r : (boundary_n (TraceDepth k n) G) .base)
  (p : TraceInput k n G I m l r)
  (w : (boundary_n (TraceDepth k n) G) .fibre r)
  : eq ((boundary_n n LocalTupleFamily) .fibre (trace_end k n G I m l r p))
      (trace_value k n G I m l r p w) (trace_tuple_centre k n G I m l r p)
  ≔
  let s ≔ trace_end k n G I m l r p in
  boundary_contraction_n n LocalTupleFamily local_tuple_contr s
    .contract (trace_value k n G I m l r p w)

{` The next request uses the actual child boundary. No seed or
chosen interior is used in computing that transition. `}
def trace_tuple_centre_child (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  (r : (boundary_n (TraceDepth (suc. k) n) G) .base)
  (p : TraceInput (suc. k) n G I m l r)
  : let d ≔ TraceDepth k n in
    let q ≔ shift_rep d G .base r in
    let f ≔ child_at_depth d G I m in
    eq
      ((boundary_n n LocalTupleFamily) .fibre
         (trace_end k n G I m l (f .base (q, p .fst)) (p .snd)))
      (trace_tuple_centre (suc. k) n G I m l r p)
      (trace_tuple_centre k n G I m l (f .base (q, p .fst)) (p .snd))
  ≔ rfl.

def forward_right_trace_centre (k n : Dim)
  (r : (boundary_n (TraceDepth k n) ForwardFamily) .base)
  (p : TraceInput k n ForwardFamily ForwardFreshInput forward_child_map
         forward_right_tuple_source r)
  : (boundary_n n LocalTupleFamily) .fibre
      (trace_end k n ForwardFamily ForwardFreshInput forward_child_map
         forward_right_tuple_source r p)
  ≔ trace_tuple_centre k n ForwardFamily ForwardFreshInput forward_child_map
      forward_right_tuple_source r p

def forward_left_trace_centre (k n : Dim)
  (r : (boundary_n (TraceDepth k n) ForwardFamily) .base)
  (p : TraceInput k n ForwardFamily ForwardFreshInput forward_child_map
         forward_left_tuple_source r)
  : (boundary_n n LocalTupleFamily) .fibre
      (trace_end k n ForwardFamily ForwardFreshInput forward_child_map
         forward_left_tuple_source r p)
  ≔ trace_tuple_centre k n ForwardFamily ForwardFreshInput forward_child_map
      forward_left_tuple_source r p

def backward_right_trace_centre (k n : Dim)
  (r : (boundary_n (TraceDepth k n) BackwardFamily) .base)
  (p : TraceInput k n BackwardFamily BackwardFreshInput backward_child_map
         backward_right_tuple_source r)
  : (boundary_n n LocalTupleFamily) .fibre
      (trace_end k n BackwardFamily BackwardFreshInput backward_child_map
         backward_right_tuple_source r p)
  ≔ trace_tuple_centre k n BackwardFamily BackwardFreshInput backward_child_map
      backward_right_tuple_source r p

def backward_left_trace_centre (k n : Dim)
  (r : (boundary_n (TraceDepth k n) BackwardFamily) .base)
  (p : TraceInput k n BackwardFamily BackwardFreshInput backward_child_map
         backward_left_tuple_source r)
  : (boundary_n n LocalTupleFamily) .fibre
      (trace_end k n BackwardFamily BackwardFreshInput backward_child_map
         backward_left_tuple_source r p)
  ≔ trace_tuple_centre k n BackwardFamily BackwardFreshInput backward_child_map
      backward_left_tuple_source r p
