import "../foundations/outer_fragment"
import "backward_specs"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/boundary_axes"
import "../boundary/fresh_boundary"
import "../boundary/direct_fresh_axes"
import "../boundary/direct_fresh_parameters"
import "../boundary/boundary_decoration"
import "fresh_child_uniform"
import "fresh_local_uniform"
import "observation_families"
import "comparison_tower"
import "../foundations/bridge_equivalence"
import "../foundations/dependent_equality"
import "../boundary/compatible_sections"
import "forward_specs"
import "forward"
import "abstract_forward_transfer"

def AbstractForwardState : Type ≔ sig (
  N : BridgeEquivInterface,
  A : Type,
  B : Type,
  e : Eqv A B,
  Af : isFibrant A )

def AbstractForwardFibre (s : AbstractForwardState) : Type
  ≔ Pair (isFibrant (s .B))
      (FibrancyComparisonWithBridgeEquiv (s .N) (s .A) (s .B) (s .e)
         (s .Af))

def AbstractForwardFamily : Family ≔ (
  base ≔ AbstractForwardState,
  fibre ≔ AbstractForwardFibre)

def AbstractForwardFreshInput (x : Cell AbstractForwardState) : Type
  ≔ Pair (x .lo .B) (b ↦ x .hi .B)

def abstract_forward_child_map
  : FamMap
      (DecoratedFamily (CompleteFamily AbstractForwardFamily)
         AbstractForwardFreshInput) AbstractForwardFamily
  ≔ (
  base ≔ s ↦
    let x ≔ s .fst in
    let b0 ≔ s .snd .fst in
    let b1 ≔ s .snd .snd in
    (N ≔ x .lo .N,
     A ≔ x .mid .A (x .lo .e .fro b0) (x .hi .e .fro b1),
     B ≔ x .mid .B b0 b1,
     e ≔
       x
         .lo
         .N (x .lo .A) (x .hi .A) (x .mid .A) (x .lo .B) (x .hi .B)
           (x .mid .B) (x .lo .e) (x .hi .e) (x .mid .e) b0 b1,
     Af ≔ x .mid .Af .id (x .lo .e .fro b0) (x .hi .e .fro b1)),
  fibre ≔ s z ↦ (
    z .snd .snd .fst .id (s .snd .fst) (s .snd .snd),
    z .snd .snd .snd .id (s .snd .fst) (s .snd .snd)))

def abstract_forward_cell_right
  : FamMap (CompleteFamily AbstractForwardFamily) CompatibleSectionFamily
  ≔ (
  base ≔ x ↦
    forward_right_spec (x .lo .A) (x .hi .A) (x .lo .B) (x .hi .B)
      (x .mid .A) (x .mid .B) (x .lo .e) (x .hi .e) (x .mid .e) (x .lo .Af)
      (x .hi .Af) (x .mid .Af),
  fibre ≔ x z ↦ (
    obs ≔ b ↦ (z .snd .snd .fst .trr b, z .snd .snd .fst .liftr b),
    wit ≔ a ↦ (z .snd .snd .snd .trr a, z .snd .snd .snd .liftr a)))

def abstract_forward_cell_left
  : FamMap (CompleteFamily AbstractForwardFamily) CompatibleSectionFamily
  ≔ (
  base ≔ x ↦
    forward_left_spec (x .lo .A) (x .hi .A) (x .lo .B) (x .hi .B)
      (x .mid .A) (x .mid .B) (x .lo .e) (x .hi .e) (x .mid .e) (x .lo .Af)
      (x .hi .Af) (x .mid .Af),
  fibre ≔ x z ↦ (
    obs ≔ b ↦ (z .snd .snd .fst .trl b, z .snd .snd .fst .liftl b),
    wit ≔ a ↦ (z .snd .snd .snd .trl a, z .snd .snd .snd .liftl a)))

def abstract_forward_centre (s : AbstractForwardState)
  : AbstractForwardFibre s
  ≔ (
  forward_transfer_with_bridge_equiv (s .N) (s .A) (s .B) (s .e) (s .Af),
  forward_comparison_with_bridge_equiv (s .N) (s .A) (s .B) (s .e) (s .Af))

def abstract_forward_rep : Rep ForwardFamily AbstractForwardFamily ≔ (
  base ≔ s ↦ (N ≔ bridge_equiv, A ≔ s .A, B ≔ s .B, e ≔ s .e, Af ≔ s .Af),
  fibre ≔ s ↦ id_eqv (ForwardFibre s))
