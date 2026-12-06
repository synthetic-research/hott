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

{` The child transition is evaluated on the actual complete bridge.
Its base depends on the prescribed boundary and the chosen input,
not on the missing interior witness. `}
def BoundaryCell (G : Family) (r : BoundaryBase G) : Cell (G .base) ≔ (
  lo ≔ r .s0,
  hi ≔ r .s1,
  mid ≔ r .s2)

def ChildInput (G : Family) (I : (CompleteFamily G) .base → Type)
  (r : BoundaryBase G)
  : Type
  ≔ I (BoundaryCell G r)

def boundary_child_map (G : Family) (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  : FamMap (DecoratedFamily (boundary_family G) (ChildInput G I)) G
  ≔ (
  base ≔ s ↦ m .base (BoundaryCell G (s .fst), s .snd),
  fibre ≔ s w ↦
    m .fibre (BoundaryCell G (s .fst), s .snd)
      (s .fst .z0, (s .fst .z1, w)))

def shift_map (n : Dim) (G : Family)
  : FamMap (boundary_n (suc. n) G) (boundary_n n (boundary_family G))
  ≔ (
  base ≔ shift_rep n G .base,
  fibre ≔ r w ↦ shift_rep n G .fibre r .fro w)

def child_at_depth (n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  : FamMap (DecAt n (boundary_family G) (ChildInput G I)) (boundary_n n G)
  ≔ dec_apply_n n (boundary_family G) G (ChildInput G I)
      (boundary_child_map G I m)

{` A trace of k child evaluations followed by one local evaluation
uses k+1 distinguished axes and retains n other boundary axes.
The lengths and dimensions are internal, not generated copatterns. `}
def TraceDepth (k n : Dim) : Dim ≔ match k [
| zero. ↦ suc. n
| suc. j ↦ suc. (TraceDepth j n)]

def TraceInput (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  (r : (boundary_n (TraceDepth k n) G) .base)
  : Type
  ≔ match k [
| zero. ↦
    ParameterAt n (boundary_family G)
      (LocalTupleInput (boundary_family G) l) (shift_rep n G .base r)
| suc. j ↦
    let d ≔ TraceDepth j n in
    let q ≔ shift_rep d G .base r in
    let f ≔ child_at_depth d G I m in
    Pair (ParameterAt d (boundary_family G) (ChildInput G I) q)
      (p ↦ TraceInput j n G I m l (f .base (q, p)))]

def trace_end (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  (r : (boundary_n (TraceDepth k n) G) .base)
  (p : TraceInput k n G I m l r)
  : (boundary_n n LocalTupleFamily) .base
  ≔ match k [
| zero. ↦
    (local_tuple_map_n n (boundary_family G) l) .base
      (shift_rep n G .base r, p)
| suc. j ↦
    let d ≔ TraceDepth j n in
    let q ≔ shift_rep d G .base r in
    let f ≔ child_at_depth d G I m in
    trace_end j n G I m l (f .base (q, p .fst)) (p .snd)]

def trace_value (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  (r : (boundary_n (TraceDepth k n) G) .base)
  (p : TraceInput k n G I m l r)
  (w : (boundary_n (TraceDepth k n) G) .fibre r)
  : (boundary_n n LocalTupleFamily) .fibre (trace_end k n G I m l r p)
  ≔ match k [
| zero. ↦
    (local_tuple_map_n n (boundary_family G) l) .fibre
      (shift_rep n G .base r, p) (shift_rep n G .fibre r .fro w)
| suc. j ↦
    let d ≔ TraceDepth j n in
    let q ≔ shift_rep d G .base r in
    let f ≔ child_at_depth d G I m in
    trace_value j n G I m l (f .base (q, p .fst)) (p .snd)
      (f .fibre (q, p .fst) (shift_rep d G .fibre r .fro w))]

{` The complete terminal tuple is outer-contractible. This is
pointwise finite-trace agreement, not equality of codata or of
the functions evaluating all traces. `}
def TraceAgreement (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  : Type
  ≔ (r : (boundary_n (TraceDepth k n) G) .base)
    (p : TraceInput k n G I m l r)
    (u v : (boundary_n (TraceDepth k n) G) .fibre r)
    → eq
        ((boundary_n n LocalTupleFamily) .fibre (trace_end k n G I m l r p))
        (trace_value k n G I m l r p u) (trace_value k n G I m l r p v)

def trace_agreement (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  : TraceAgreement k n G I m l
  ≔ r p u v ↦
  let s ≔ trace_end k n G I m l r p in
  let T ≔ (boundary_n n LocalTupleFamily) .fibre s in
  let c ≔ boundary_contraction_n n LocalTupleFamily local_tuple_contr s in
  let a ≔ trace_value k n G I m l r p u in
  let b ≔ trace_value k n G I m l r p v in
  eq.cat T a (c .centre) b (c .contract a)
    (eq.inv T b (c .centre) (c .contract b))

def forward_right_trace_agreement (k n : Dim)
  : TraceAgreement k n ForwardFamily ForwardFreshInput forward_child_map
      forward_right_tuple_source
  ≔ trace_agreement k n ForwardFamily ForwardFreshInput forward_child_map
      forward_right_tuple_source

def forward_left_trace_agreement (k n : Dim)
  : TraceAgreement k n ForwardFamily ForwardFreshInput forward_child_map
      forward_left_tuple_source
  ≔ trace_agreement k n ForwardFamily ForwardFreshInput forward_child_map
      forward_left_tuple_source

def backward_right_trace_agreement (k n : Dim)
  : TraceAgreement k n BackwardFamily BackwardFreshInput backward_child_map
      backward_right_tuple_source
  ≔ trace_agreement k n BackwardFamily BackwardFreshInput
      backward_child_map backward_right_tuple_source

def backward_left_trace_agreement (k n : Dim)
  : TraceAgreement k n BackwardFamily BackwardFreshInput backward_child_map
      backward_left_tuple_source
  ≔ trace_agreement k n BackwardFamily BackwardFreshInput
      backward_child_map backward_left_tuple_source

