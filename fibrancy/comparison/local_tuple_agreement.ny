import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../comparison/backward_specs"
import "../boundary/compatible_sections"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/boundary_decoration"
import "../boundary/parameter_factor"
import "comparison_tower"
import "forward"
import "backward"
import "observation_families"

{` The tuple is the complete transport/lift observation together
with its comparison code, at the image of a specified actual input.
It is not just the first projection or the code separately. `}
def LocalTupleFamily : Family ≔ (
  base ≔ Pair SectionSpec (s ↦ s .A),
  fibre ≔ z ↦ Tuple (z .fst) (z .snd))

def local_tuple_contr (s : LocalTupleFamily .base)
  : Contr (LocalTupleFamily .fibre s)
  ≔ s .fst .c (s .snd)

{` Outer contractibility propagates to complete prescribed
relative fibres, not merely to packed cells with free faces. `}
def boundary_contraction (G : Family)
  (c : (s : G .base) → Contr (G .fibre s)) (r : BoundaryBase G)
  : Contr (BoundaryFibre G r)
  ≔ contr_bridge (G .fibre (r .s0)) (G .fibre (r .s1))
      (rel (G .fibre) (r .s2)) (c (r .s0)) (c (r .s1)) (rel c (r .s2))
      (r .z0) (r .z1)

def boundary_contraction_n (n : Dim) (G : Family)
  (c : (s : G .base) → Contr (G .fibre s))
  : (s : (boundary_n n G) .base) → Contr ((boundary_n n G) .fibre s)
  ≔ match n [
| zero. ↦ c
| suc. k ↦
    boundary_contraction (boundary_n k G) (boundary_contraction_n k G c)]

def LocalTupleInput (G : Family) (m : FamMap G CompatibleSectionFamily)
  (s : G .base)
  : Type
  ≔ (m .base s) .A

def local_tuple_map (G : Family) (m : FamMap G CompatibleSectionFamily)
  : FamMap (DecoratedFamily G (LocalTupleInput G m)) LocalTupleFamily
  ≔ (
  base ≔ s ↦ (m .base (s .fst), s .snd),
  fibre ≔ s z ↦
    compatible_section_tuple (m .base (s .fst)) (m .fibre (s .fst) z)
      (s .snd))

{` The parameter grid includes all supplied compatible input faces.
The evaluator uses the actual higher action of the local map. `}
def local_tuple_map_n (n : Dim) (G : Family)
  (m : FamMap G CompatibleSectionFamily)
  : FamMap (DecAt n G (LocalTupleInput G m))
      (boundary_n n LocalTupleFamily)
  ≔ dec_apply_n n G LocalTupleFamily (LocalTupleInput G m)
      (local_tuple_map G m)

def LocalTupleAgreement (n : Dim) (G : Family)
  (m : FamMap G CompatibleSectionFamily)
  : Type
  ≔ (r : (DecAt n G (LocalTupleInput G m)) .base)
    (u v : (DecAt n G (LocalTupleInput G m)) .fibre r)
    → let f ≔ local_tuple_map_n n G m in
      eq ((boundary_n n LocalTupleFamily) .fibre (f .base r))
        (f .fibre r u) (f .fibre r v)

def local_tuple_agreement_n (n : Dim) (G : Family)
  (m : FamMap G CompatibleSectionFamily)
  : LocalTupleAgreement n G m
  ≔ r u v ↦
  let f ≔ local_tuple_map_n n G m in
  let s ≔ f .base r in
  let T ≔ (boundary_n n LocalTupleFamily) .fibre s in
  let c ≔ boundary_contraction_n n LocalTupleFamily local_tuple_contr s in
  let a ≔ f .fibre r u in
  let b ≔ f .fibre r v in
  eq.cat T a (c .centre) b (c .contract a)
    (eq.inv T b (c .centre) (c .contract b))

{` Apply to the actual comparison observations, with no assumed
filler, extensionality or replacement unit. `}
def forward_right_tuple_source
  : FamMap (boundary_family ForwardFamily) CompatibleSectionFamily
  ≔ (
  base ≔ r ↦ forward_right (forward_boundary_of_base r),
  fibre ≔ r w ↦ (forward_observe .fibre r w) .right)

def forward_right_tuple_agreement_n (n : Dim)
  : LocalTupleAgreement n (boundary_family ForwardFamily)
      forward_right_tuple_source
  ≔ local_tuple_agreement_n n (boundary_family ForwardFamily)
      forward_right_tuple_source

def forward_left_tuple_source
  : FamMap (boundary_family ForwardFamily) CompatibleSectionFamily
  ≔ (
  base ≔ r ↦ forward_left (forward_boundary_of_base r),
  fibre ≔ r w ↦ (forward_observe .fibre r w) .left)

def forward_left_tuple_agreement_n (n : Dim)
  : LocalTupleAgreement n (boundary_family ForwardFamily)
      forward_left_tuple_source
  ≔ local_tuple_agreement_n n (boundary_family ForwardFamily)
      forward_left_tuple_source

def backward_right_tuple_source
  : FamMap (boundary_family BackwardFamily) CompatibleSectionFamily
  ≔ (
  base ≔ r ↦ backward_right (backward_boundary_of_base r),
  fibre ≔ r w ↦ (backward_observe .fibre r w) .right)

def backward_right_tuple_agreement_n (n : Dim)
  : LocalTupleAgreement n (boundary_family BackwardFamily)
      backward_right_tuple_source
  ≔ local_tuple_agreement_n n (boundary_family BackwardFamily)
      backward_right_tuple_source

def backward_left_tuple_source
  : FamMap (boundary_family BackwardFamily) CompatibleSectionFamily
  ≔ (
  base ≔ r ↦ backward_left (backward_boundary_of_base r),
  fibre ≔ r w ↦ (backward_observe .fibre r w) .left)

def backward_left_tuple_agreement_n (n : Dim)
  : LocalTupleAgreement n (boundary_family BackwardFamily)
      backward_left_tuple_source
  ≔ local_tuple_agreement_n n (boundary_family BackwardFamily)
      backward_left_tuple_source

