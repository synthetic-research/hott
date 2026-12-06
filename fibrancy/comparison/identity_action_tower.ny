import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/parameter_factor"
import "comparison_tower"
import "comparison_decomposition"
import "fresh_first_factor"
import "forward"
import "backward"
import "backward_specs"
import "comparison_composition"

{` A coherent identity comparison can change the chosen first
witness without changing the original base/equivalence. The input
contains both complete codes, not merely their local projections. `}
def ForwardActionState : Type ≔ sig (
  state : ForwardState,
  old : isFibrant (state .B),
  new : isFibrant (state .B) )

def ForwardActionFamily : Family ≔ (
  base ≔ ForwardActionState,
  fibre ≔ r ↦
    Pair
      (FibrancyComparison (r .state .A) (r .state .B) (r .state .e)
         (r .state .Af) (r .old))
      (w ↦
       FibrancyComparison (r .state .B) (r .state .B)
         (id_eqv (r .state .B)) (r .old) (r .new)))

def forward_action : FamMap ForwardActionFamily ForwardFamily ≔ (
  base ≔ r ↦ r .state,
  fibre ≔ r z ↦ (
    r .new,
    comparison_postcompose (r .state .A) (r .state .B) (r .state .e)
      (r .state .Af) (r .old) (r .new) (z .fst) (z .snd)))

def forward_action_first : FamMap ForwardActionFamily FibrancyFamily ≔ (
  base ≔ r ↦ r .state .B,
  fibre ≔ r z ↦ r .new)

def BackwardActionState : Type ≔ sig (
  state : BackwardState,
  old : isFibrant (state .A),
  new : isFibrant (state .A) )

def BackwardActionFamily : Family ≔ (
  base ≔ BackwardActionState,
  fibre ≔ r ↦
    Pair
      (FibrancyComparison (r .state .A) (r .state .B) (r .state .e)
         (r .old) (r .state .Bf))
      (w ↦
       FibrancyComparison (r .state .A) (r .state .A)
         (id_eqv (r .state .A)) (r .new) (r .old)))

def backward_action : FamMap BackwardActionFamily BackwardFamily ≔ (
  base ≔ r ↦ r .state,
  fibre ≔ r z ↦ (
    r .new,
    comparison_precompose (r .state .A) (r .state .B) (r .state .e)
      (r .new) (r .old) (r .state .Bf) (z .snd) (z .fst)))

def backward_action_first : FamMap BackwardActionFamily FibrancyFamily ≔ (
  base ≔ r ↦ r .state .A,
  fibre ≔ r z ↦ r .new)

{` The full boundary action preserves composition of the actual maps.
This is induction on internal dimension, not function extensionality. `}
def map_compose_n (n : Dim) (G H K : Family) (u : FamMap G H)
  (v : FamMap H K)
  : eq (FamMap (boundary_n n G) (boundary_n n K))
      (map_n n G K (map_compose G H K u v))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (map_n n G H u) (map_n n H K v))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k H in
    let W ≔ boundary_n k K in
    outer.ap (FamMap U W) (FamMap (boundary_family U) (boundary_family W))
      (map_boundary U W) (map_n k G K (map_compose G H K u v))
      (map_compose U V W (map_n k G H u) (map_n k H K v))
      (map_compose_n k G H K u v)]

def forward_action_first_n (n : Dim)
  : eq
      (FamMap (boundary_n n ForwardActionFamily)
         (boundary_n n FibrancyFamily))
      (map_n n ForwardActionFamily FibrancyFamily forward_action_first)
      (map_compose (boundary_n n ForwardActionFamily)
         (boundary_n n ForwardFamily) (boundary_n n FibrancyFamily)
         (map_n n ForwardActionFamily ForwardFamily forward_action)
         (map_n n ForwardFamily FibrancyFamily forward_first))
  ≔ map_compose_n n ForwardActionFamily ForwardFamily FibrancyFamily
      forward_action forward_first

def backward_action_first_n (n : Dim)
  : eq
      (FamMap (boundary_n n BackwardActionFamily)
         (boundary_n n FibrancyFamily))
      (map_n n BackwardActionFamily FibrancyFamily backward_action_first)
      (map_compose (boundary_n n BackwardActionFamily)
         (boundary_n n BackwardFamily) (boundary_n n FibrancyFamily)
         (map_n n BackwardActionFamily BackwardFamily backward_action)
         (map_n n BackwardFamily FibrancyFamily backward_first))
  ≔ map_compose_n n BackwardActionFamily BackwardFamily FibrancyFamily
      backward_action backward_first

{` Produce the entire comparison witness at the composed boundary.
The equality above certifies the actual chosen first at every depth. `}
def forward_action_n (n : Dim)
  : FamMap (boundary_n n ForwardActionFamily) (boundary_n n ForwardFamily)
  ≔ map_n n ForwardActionFamily ForwardFamily forward_action

def backward_action_n (n : Dim)
  : FamMap (boundary_n n BackwardActionFamily)
      (boundary_n n BackwardFamily)
  ≔ map_n n BackwardActionFamily BackwardFamily backward_action
