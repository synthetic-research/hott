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
import "../boundary/compatible_sections"
import "comparison_tower"
import "fresh_child_uniform"
import "fresh_local_uniform"
import "observation_families"
import "local_tuple_agreement"

{` Fresh marking is degeneration of the entire given state, including
all its faces. Marking an existing axis consumes the outermost existing
direction. The fuel is the plan, not the boundary dimension. `}
def RequestMark : Type ≔ data [ request_fresh. | request_existing. ]

def request_mark_depth (m : RequestMark) (n : Dim) : Dim ≔ match m [
| request_fresh. ↦ n
| request_existing. ↦ suc. n]

def request_mark_cell (m : RequestMark) (n : Dim) (G : Family)
  (r : (boundary_n (request_mark_depth m n) G) .base)
  : Cell ((boundary_n n G) .base)
  ≔ match m [
| request_fresh. ↦ (lo ≔ r, hi ≔ r, mid ≔ rel r)
| request_existing. ↦ existing_cell n zero. G r]

def request_mark_witness (m : RequestMark) (n : Dim) (G : Family)
  (r : (boundary_n (request_mark_depth m n) G) .base)
  (w : (boundary_n (request_mark_depth m n) G) .fibre r)
  : (CompleteFamily (boundary_n n G)) .fibre (request_mark_cell m n G r)
  ≔ match m [
| request_fresh. ↦ (w, (w, rel w))
| request_existing. ↦ existing_cell_witness n zero. G r w]

def RequestParameter (m : RequestMark) (n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (r : (boundary_n (request_mark_depth m n) G) .base)
  : Type
  ≔ DirectFreshParam n G I (request_mark_cell m n G r)

def request_step_base (mark : RequestMark) (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n (request_mark_depth mark n) G) .base)
  (p : RequestParameter mark n G I r)
  : (boundary_n n H) .base
  ≔ direct_fresh_param_boundary n G H I m (request_mark_cell mark n G r) p

def request_step_value (mark : RequestMark) (n : Dim) (G H : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) H)
  (r : (boundary_n (request_mark_depth mark n) G) .base)
  (p : RequestParameter mark n G I r)
  (w : (boundary_n (request_mark_depth mark n) G) .fibre r)
  : (boundary_n n H) .fibre (request_step_base mark n G H I m r p)
  ≔
  let x ≔ request_mark_cell mark n G r in
  let u ≔ direct_interchange n G in
  (dec_apply_n n (CompleteFamily G) H I m) .fibre (u .base x, p)
    (u .fibre x (request_mark_witness mark n G r w))

{` The local request carries the source input of the
complete tuple. Its dependent code is never selected separately. `}
def RequestLocalInput (G : Family)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (x : (CompleteFamily G) .base)
  : Type
  ≔ (l .base x) .A

def request_local_map (G : Family)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  : FamMap (DecoratedFamily (CompleteFamily G) (RequestLocalInput G l))
      LocalTupleFamily
  ≔ (
  base ≔ s ↦ (l .base (s .fst), s .snd),
  fibre ≔ s z ↦
    compatible_section_tuple (l .base (s .fst)) (l .fibre (s .fst) z)
      (s .snd))

def RequestPlan : Type ≔ data [
| request_finish. (mark : RequestMark)
| request_advance. (mark : RequestMark) (rest : RequestPlan) ]

def request_depth (plan : RequestPlan) (n : Dim) : Dim ≔ match plan [
| request_finish. mark ↦ request_mark_depth mark n
| request_advance. mark rest ↦
    request_mark_depth mark (request_depth rest n)]

def RequestInput (plan : RequestPlan) (n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (r : (boundary_n (request_depth plan n) G) .base)
  : Type
  ≔ match plan [
| request_finish. mark ↦
    RequestParameter mark n G (RequestLocalInput G l) r
| request_advance. mark rest ↦
    let d ≔ request_depth rest n in
    Pair (RequestParameter mark d G I r)
      (p ↦
       RequestInput rest n G I m l (request_step_base mark d G G I m r p))]

def request_end (plan : RequestPlan) (n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (r : (boundary_n (request_depth plan n) G) .base)
  (p : RequestInput plan n G I m l r)
  : (boundary_n n LocalTupleFamily) .base
  ≔ match plan [
| request_finish. mark ↦
    request_step_base mark n G LocalTupleFamily (RequestLocalInput G l)
      (request_local_map G l) r p
| request_advance. mark rest ↦
    request_end rest n G I m l
      (request_step_base mark (request_depth rest n) G G I m r (p .fst))
      (p .snd)]

def request_value (plan : RequestPlan) (n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (r : (boundary_n (request_depth plan n) G) .base)
  (p : RequestInput plan n G I m l r)
  (w : (boundary_n (request_depth plan n) G) .fibre r)
  : (boundary_n n LocalTupleFamily) .fibre (request_end plan n G I m l r p)
  ≔ match plan [
| request_finish. mark ↦
    request_step_value mark n G LocalTupleFamily (RequestLocalInput G l)
      (request_local_map G l) r p w
| request_advance. mark rest ↦
    let d ≔ request_depth rest n in
    request_value rest n G I m l
      (request_step_base mark d G G I m r (p .fst)) (p .snd)
      (request_step_value mark d G G I m r (p .fst) w)]

def request_centre (plan : RequestPlan) (n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (r : (boundary_n (request_depth plan n) G) .base)
  (p : RequestInput plan n G I m l r)
  : (boundary_n n LocalTupleFamily) .fibre (request_end plan n G I m l r p)
  ≔ boundary_contraction_n n LocalTupleFamily local_tuple_contr
      (request_end plan n G I m l r p) .centre

def request_centre_agrees (plan : RequestPlan) (n : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (r : (boundary_n (request_depth plan n) G) .base)
  (p : RequestInput plan n G I m l r)
  (w : (boundary_n (request_depth plan n) G) .fibre r)
  : eq
      ((boundary_n n LocalTupleFamily) .fibre
         (request_end plan n G I m l r p))
      (request_value plan n G I m l r p w)
      (request_centre plan n G I m l r p)
  ≔ boundary_contraction_n n LocalTupleFamily local_tuple_contr
        (request_end plan n G I m l r p)
      .contract (request_value plan n G I m l r p w)

{` A fresh-only plan has arbitrary fuel even at dimension zero.
The equation is internal and does not assume dimension irrelevance. `}
def fresh_request_plan (k : Dim) : RequestPlan ≔ match k [
| zero. ↦ request_finish. request_fresh.
| suc. j ↦ request_advance. request_fresh. (fresh_request_plan j)]

def fresh_request_depth (k n : Dim)
  : eq Dim (request_depth (fresh_request_plan k) n) n
  ≔ match k [ zero. ↦ rfl. | suc. j ↦ fresh_request_depth j n ]

def forward_right_request_centre (plan : RequestPlan) (n : Dim)
  (r : (boundary_n (request_depth plan n) ForwardFamily) .base)
  (p : RequestInput plan n ForwardFamily ForwardFreshInput
         forward_child_map forward_cell_right r)
  : (boundary_n n LocalTupleFamily) .fibre
      (request_end plan n ForwardFamily ForwardFreshInput forward_child_map
         forward_cell_right r p)
  ≔ request_centre plan n ForwardFamily ForwardFreshInput forward_child_map
      forward_cell_right r p

def forward_left_request_centre (plan : RequestPlan) (n : Dim)
  (r : (boundary_n (request_depth plan n) ForwardFamily) .base)
  (p : RequestInput plan n ForwardFamily ForwardFreshInput
         forward_child_map forward_cell_left r)
  : (boundary_n n LocalTupleFamily) .fibre
      (request_end plan n ForwardFamily ForwardFreshInput forward_child_map
         forward_cell_left r p)
  ≔ request_centre plan n ForwardFamily ForwardFreshInput forward_child_map
      forward_cell_left r p

def backward_right_request_centre (plan : RequestPlan) (n : Dim)
  (r : (boundary_n (request_depth plan n) BackwardFamily) .base)
  (p : RequestInput plan n BackwardFamily BackwardFreshInput
         backward_child_map backward_cell_right r)
  : (boundary_n n LocalTupleFamily) .fibre
      (request_end plan n BackwardFamily BackwardFreshInput
         backward_child_map backward_cell_right r p)
  ≔ request_centre plan n BackwardFamily BackwardFreshInput
      backward_child_map backward_cell_right r p

def backward_left_request_centre (plan : RequestPlan) (n : Dim)
  (r : (boundary_n (request_depth plan n) BackwardFamily) .base)
  (p : RequestInput plan n BackwardFamily BackwardFreshInput
         backward_child_map backward_cell_left r)
  : (boundary_n n LocalTupleFamily) .fibre
      (request_end plan n BackwardFamily BackwardFreshInput
         backward_child_map backward_cell_left r p)
  ≔ request_centre plan n BackwardFamily BackwardFreshInput
      backward_child_map backward_cell_left r p
