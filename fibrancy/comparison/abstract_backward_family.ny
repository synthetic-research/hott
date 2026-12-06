import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../foundations/inverse"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/parameter_selection"
import "../boundary/direct_fresh_axes"
import "../boundary/direct_fresh_parameters"
import "../boundary/fresh_input_pair"
import "backward_specs"
import "observation_families"
import "../boundary/hereditary_inhabitance"
import "backward"
import "comparison_tower"
import "abstract_backward_transfer"

{` The child-equivalence constructor is independent of its concrete implementation . `}
def AbstractBackwardState : Type ≔ sig (
  N : BridgeEquivInterface,
  A : Type,
  B : Type,
  e : Eqv A B,
  Bf : isFibrant B )

def AbstractBackwardFibre (s : AbstractBackwardState) : Type
  ≔ Pair (isFibrant (s .A))
      (f ↦
       FibrancyComparisonWithBridgeEquiv (s .N) (s .A) (s .B) (s .e) f
         (s .Bf))

def AbstractBackwardFamily : Family ≔ (
  base ≔ AbstractBackwardState,
  fibre ≔ AbstractBackwardFibre)

def abstract_backward_centre (s : AbstractBackwardState)
  : AbstractBackwardFibre s
  ≔ (
  backward_transfer_with_bridge_equiv (s .N) (s .A) (s .B) (s .e) (s .Bf),
  backward_comparison_with_bridge_equiv (s .N) (s .A) (s .B) (s .e) (s .Bf))

def abstract_backward_rep : Rep BackwardFamily AbstractBackwardFamily ≔ (
  base ≔ s ↦ (N ≔ bridge_equiv, A ≔ s .A, B ≔ s .B, e ≔ s .e, Bf ≔ s .Bf),
  fibre ≔ s ↦ id_eqv (BackwardFibre s))

def AbstractBackwardComplete : Family
  ≔ CompleteFamily AbstractBackwardFamily

def AbstractBackwardA (x : Cell AbstractBackwardState) : Type
  ≔ Pair (x .lo .A) (a ↦ x .hi .A)

def AbstractBackwardB (x : Cell AbstractBackwardState) : Type
  ≔ Pair (x .lo .B) (b ↦ x .hi .B)

def AbstractBackwardPick (x : Cell AbstractBackwardState)
  (a : AbstractBackwardA x)
  : Type
  ≔ Pair (Fibre (x .lo .B) (x .lo .A) (x .lo .e .fro) (a .fst))
      (u ↦ Fibre (x .hi .B) (x .hi .A) (x .hi .e .fro) (a .snd))

def abstract_backward_inverse (x : Cell AbstractBackwardState)
  (b : AbstractBackwardB x)
  : AbstractBackwardA x
  ≔ (x .lo .e .fro (b .fst), x .hi .e .fro (b .snd))

def abstract_backward_required (x : Cell AbstractBackwardState)
  (b : AbstractBackwardB x)
  : AbstractBackwardPick x (abstract_backward_inverse x b)
  ≔ ((b .fst, rfl.), (b .snd, rfl.))

def abstract_backward_selected (x : Cell AbstractBackwardState)
  (a : AbstractBackwardA x)
  : AbstractBackwardPick x a
  ≔ (
  (x .lo .e .to (a .fst), x .lo .e .fro_to (a .fst)),
  (x .hi .e .to (a .snd), x .hi .e .fro_to (a .snd)))

def abstract_backward_pick_contr (x : Cell AbstractBackwardState)
  (a : AbstractBackwardA x)
  : Contr (AbstractBackwardPick x a)
  ≔ sigma_contr (Fibre (x .lo .B) (x .lo .A) (x .lo .e .fro) (a .fst))
      (u ↦ Fibre (x .hi .B) (x .hi .A) (x .hi .e .fro) (a .snd))
      (eqv_fibre (x .lo .B) (x .lo .A)
         (inverse_eqv (x .lo .A) (x .lo .B) (x .lo .e)) (a .fst))
      (u ↦
       eqv_fibre (x .hi .B) (x .hi .A)
         (inverse_eqv (x .hi .A) (x .hi .B) (x .hi .e)) (a .snd))

def AbstractBackwardChoice (x : Cell AbstractBackwardState) : Type
  ≔ Pair (AbstractBackwardA x) (AbstractBackwardPick x)

def abstract_backward_choice (x : Cell AbstractBackwardState)
  (a : AbstractBackwardA x) (u : AbstractBackwardPick x a)
  : AbstractBackwardChoice x
  ≔ (a, u)

def abstract_backward_child_state (x : Cell AbstractBackwardState)
  (d : AbstractBackwardChoice x)
  : AbstractBackwardState
  ≔ (
  N ≔ x .lo .N,
  A ≔ x .mid .A (d .fst .fst) (d .fst .snd),
  B ≔ x .mid .B (d .snd .fst .fst) (d .snd .snd .fst),
  e ≔
    bridge_equiv_at_with (x .lo .N) (x .lo .A) (x .hi .A) (x .lo .B)
      (x .hi .B) (x .mid .A) (x .mid .B) (x .lo .e) (x .hi .e) (x .mid .e)
      (d .fst .fst) (d .fst .snd) (d .snd .fst .fst) (d .snd .snd .fst)
      (d .snd .fst .snd) (d .snd .snd .snd),
  Bf ≔ x .mid .Bf .id (d .snd .fst .fst) (d .snd .snd .fst))

def abstract_backward_child_code_at (x : Cell AbstractBackwardState)
  (z : AbstractBackwardComplete .fibre x) (a0 : x .lo .A) (a1 : x .hi .A)
  (b0 : x .lo .B) (b1 : x .hi .B)
  (p0 : eq (x .lo .A) (x .lo .e .fro b0) a0)
  (p1 : eq (x .hi .A) (x .hi .e .fro b1) a1)
  : FibrancyComparisonWithBridgeEquiv (x .lo .N) (x .mid .A a0 a1)
      (x .mid .B b0 b1)
      (bridge_equiv_at_with (x .lo .N) (x .lo .A) (x .hi .A) (x .lo .B)
         (x .hi .B) (x .mid .A) (x .mid .B) (x .lo .e) (x .hi .e)
         (x .mid .e) a0 a1 b0 b1 p0 p1) (z .snd .snd .fst .id a0 a1)
      (x .mid .Bf .id b0 b1)
  ≔ match p0, p1 [ rfl., rfl. ↦ z .snd .snd .snd .id b0 b1 ]

def abstract_backward_child_map
  : FamMap
      (DecoratedFamily AbstractBackwardComplete AbstractBackwardChoice)
      AbstractBackwardFamily
  ≔ (
  base ≔ s ↦ abstract_backward_child_state (s .fst) (s .snd),
  fibre ≔ s z ↦ (
    z .snd .snd .fst .id (s .snd .fst .fst) (s .snd .fst .snd),
    abstract_backward_child_code_at (s .fst) z (s .snd .fst .fst)
      (s .snd .fst .snd) (s .snd .snd .fst .fst) (s .snd .snd .snd .fst)
      (s .snd .snd .fst .snd) (s .snd .snd .snd .snd)))

def abstract_backward_right
  : FamMap AbstractBackwardComplete CompatibleSectionFamily
  ≔ (
  base ≔ x ↦
    backward_right_spec (x .lo .A) (x .hi .A) (x .lo .B) (x .hi .B)
      (x .mid .A) (x .mid .B) (x .lo .e) (x .hi .e) (x .mid .e) (x .lo .Bf)
      (x .hi .Bf) (x .mid .Bf),
  fibre ≔ x z ↦ (
    obs ≔ a ↦ (z .snd .snd .fst .trr a, z .snd .snd .fst .liftr a),
    wit ≔ a ↦ (z .snd .snd .snd .trr a, z .snd .snd .snd .liftr a)))

def abstract_backward_left
  : FamMap AbstractBackwardComplete CompatibleSectionFamily
  ≔ (
  base ≔ x ↦
    backward_left_spec (x .lo .A) (x .hi .A) (x .lo .B) (x .hi .B)
      (x .mid .A) (x .mid .B) (x .lo .e) (x .hi .e) (x .mid .e) (x .lo .Bf)
      (x .hi .Bf) (x .mid .Bf),
  fibre ≔ x z ↦ (
    obs ≔ a ↦ (z .snd .snd .fst .trl a, z .snd .snd .fst .liftl a),
    wit ≔ a ↦ (z .snd .snd .snd .trl a, z .snd .snd .snd .liftl a)))
