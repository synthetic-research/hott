import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "backward_transfer"
import "outer_criterion"
import "../boundary/hereditary_inhabitance"
import "hereditary_criterion"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/hereditary_presentation"
import "forward"
import "backward"

{` For these closed families, the dimension-indexed tower is a closed
presentation. This is the exact missing uniform filling interface. `}
def ForwardFamily : Family ≔ (base ≔ ForwardState, fibre ≔ ForwardFibre)

def BackwardFamily : Family ≔ (base ≔ BackwardState, fibre ≔ BackwardFibre)

def forward_tower_presentation (f : AllFillers ForwardFamily)
  : ClosedPresentation (TowerBase ForwardFamily) (TowerFibre ForwardFamily)
  ≔ [
| .choose ↦ tower_choose ForwardFamily f
| .next.p ↦ tower_next ForwardFamily]

def backward_tower_presentation (f : AllFillers BackwardFamily)
  : ClosedPresentation (TowerBase BackwardFamily)
      (TowerFibre BackwardFamily)
  ≔ [
| .choose ↦ tower_choose BackwardFamily f
| .next.p ↦ tower_next BackwardFamily]

def forward_hereditary_from_fillers (f : AllFillers ForwardFamily)
  : AllHereditary ForwardFamily
  ≔ s ↦
    hereditary_presented (TowerBase ForwardFamily)
      (TowerFibre ForwardFamily) (forward_tower_presentation f)
      (n ≔ zero., s ≔ s)

def backward_hereditary_from_fillers (f : AllFillers BackwardFamily)
  : AllHereditary BackwardFamily
  ≔ s ↦
    hereditary_presented (TowerBase BackwardFamily)
      (TowerFibre BackwardFamily) (backward_tower_presentation f)
      (n ≔ zero., s ≔ s)

def ComparisonFillers : Type ≔ sig (
  forward : AllFillers ForwardFamily,
  backward : AllFillers BackwardFamily )

def comparison_hereditary11_from_fillers (f : ComparisonFillers)
  (A B : Type) (e : Eqv A B)
  : ComparisonHereditary11 A B e
  ≔ (
  cr ≔ Af ↦
    forward_hereditary_from_fillers (f .forward)
      (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af),
  cl ≔ Bf ↦
    backward_hereditary_from_fillers (f .backward)
      (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf))

def comparison_bisim_from_fillers (f : ComparisonFillers) (A B : Type)
  (e : Eqv A B)
  : isBisim (isFibrant A) (isFibrant B) (FibrancyComparison A B e)
  ≔ comparison_bisim_from_hereditary11 A B e
      (comparison_hereditary11_from_fillers f A B e)

def ComparisonBisimulation : Type
  ≔ (A B : Type) (e : Eqv A B)
    → isBisim (isFibrant A) (isFibrant B) (FibrancyComparison A B e)

def fillers_from_comparison_bisim (b : ComparisonBisimulation)
  : ComparisonFillers
  ≔ (
  forward ≔
    all_fillers_from_hereditary ForwardFamily
      (s ↦
       comparison_hereditary11_from_bisim (s .A) (s .B) (s .e)
           (b (s .A) (s .B) (s .e))
       .cr (s .Af)),
  backward ≔
    all_fillers_from_hereditary BackwardFamily
      (s ↦
       comparison_hereditary11_from_bisim (s .A) (s .B) (s .e)
           (b (s .A) (s .B) (s .e))
       .cl (s .Bf)))

