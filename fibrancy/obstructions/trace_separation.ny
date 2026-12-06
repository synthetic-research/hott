import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/compatible_sections"
import "../comparison/backward_specs"
import "../comparison/comparison_tower"
import "../comparison/observation_families"
import "../comparison/local_tuple_agreement"
import "../comparison/recursive_tuple_trace"
import "../comparison/unital_successor"
import "../comparison/endpoint_replacement"
import "../comparison/forward"
import "../comparison/backward"
import "root_eta"
import "observation_injectivity"

{` The trace language of XXXVII-F terminates in contractible
tuples. Thus reflection of its pointwise equalities is not a
small coherence hypothesis: at the indicated dimension it is
equivalent, as a provability condition, to outer thinness. `}
def OuterThinAt (n : Dim) (G : Family) : Type
  ≔ (r : (boundary_n n G) .base) (u v : (boundary_n n G) .fibre r)
    → eq ((boundary_n n G) .fibre r) u v

def TraceReflectsAt (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  : Type
  ≔ (r : (boundary_n (TraceDepth k n) G) .base)
    (u v : (boundary_n (TraceDepth k n) G) .fibre r) →
    ((p : TraceInput k n G I m l r)
     → eq
         ((boundary_n n LocalTupleFamily) .fibre
            (trace_end k n G I m l r p)) (trace_value k n G I m l r p u)
         (trace_value k n G I m l r p v))
    → eq ((boundary_n (TraceDepth k n) G) .fibre r) u v

def thin_from_trace_reflection (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  (h : TraceReflectsAt k n G I m l)
  : OuterThinAt (TraceDepth k n) G
  ≔ r u v ↦ h r u v (p ↦ trace_agreement k n G I m l r p u v)

def trace_reflection_from_thin (k n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (boundary_family G) CompatibleSectionFamily)
  (h : OuterThinAt (TraceDepth k n) G)
  : TraceReflectsAt k n G I m l
  ≔ r u v p ↦ h r u v

def thin_contraction (n : Dim) (G : Family) (f : FillAt n G)
  (h : OuterThinAt n G) (r : (boundary_n n G) .base)
  : Contr ((boundary_n n G) .fibre r)
  ≔ (centre ≔ f r, contract ≔ w ↦ h r w (f r))

{` Thinness of the native bridge fibres already implies the
particular replacement units. No trace completeness is used. `}
def forward_unit_from_thin (h : OuterThinAt (suc. zero.) ForwardFamily)
  : ForwardReplacementUnit
  ≔ r w ↦
    h (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1)
      (forward_replace r w (r .z0) (r .z1)) w

def backward_unit_from_thin (h : OuterThinAt (suc. zero.) BackwardFamily)
  : BackwardReplacementUnit
  ≔ r w ↦
    h (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ r .z1)
      (backward_replace r w (r .z0) (r .z1)) w

{` A counterexample to UNRESTRICTED trace reflection. Even nonempty
constant local observations, with a total child map, need not
separate native higher values. This does not instantiate either
of the actual comparison families. `}
def TrivialTraceSpec : SectionSpec ≔ (
  A ≔ Unit,
  B ≔ Unit,
  e ≔ id_eqv Unit,
  O ≔ b ↦ Unit,
  Code ≔ a z ↦ Unit,
  c ≔ a ↦ (centre ≔ ((), ()), contract ≔ z ↦ rfl.),
  selected ≔ b ↦ (),
  witness ≔ a ↦ ())

def RootTraceFamily : Family ≔ ConstantFamily Edge

def RootTraceInput (x : (CompleteFamily RootTraceFamily) .base) : Type
  ≔ Unit

def root_trace_child
  : FamMap
      (DecoratedFamily (CompleteFamily RootTraceFamily) RootTraceInput)
      RootTraceFamily
  ≔ (base ≔ s ↦ (), fibre ≔ s z ↦ e)

def root_trace_local
  : FamMap (boundary_family RootTraceFamily) CompatibleSectionFamily
  ≔ (
  base ≔ s ↦ TrivialTraceSpec,
  fibre ≔ s z ↦ (obs ≔ b ↦ (), wit ≔ a ↦ ()))

def root_trace_boundary : BoundaryBase RootTraceFamily ≔ (
  s0 ≔ (),
  s1 ≔ (),
  s2 ≔ (),
  z0 ≔ e,
  z1 ≔ e)

def no_root_trace_reflection
  (h : TraceReflectsAt zero. zero. RootTraceFamily RootTraceInput
         root_trace_child root_trace_local)
  : Empty
  ≔
  let k
    ≔ thin_from_trace_reflection zero. zero. RootTraceFamily RootTraceInput
        root_trace_child root_trace_local h root_trace_boundary p_good p in
  let G ≔ Br Type Unit Unit in
  let q ≔ outer.ap (Br Edge e e) G (z ↦ z .root.2) p_good p k in
  (outer.tr G (Q ↦ Q () ()) (rel Unit) (Gel Unit Unit (a b ↦ Empty)) q ())
    .ungel
