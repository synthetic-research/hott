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

def BackwardFamily : Family ≔ (base ≔ BackState, fibre ≔ BackFibre)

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

def forward_total_from_fillers (f : AllFillers ForwardFamily)
  : AllTotal ForwardFamily
  ≔ s ↦
    total_presented (TowerBase ForwardFamily) (TowerFibre ForwardFamily)
      (forward_tower_presentation f) (n ≔ zero., s ≔ s)

def backward_total_from_fillers (f : AllFillers BackwardFamily)
  : AllTotal BackwardFamily
  ≔ s ↦
    total_presented (TowerBase BackwardFamily) (TowerFibre BackwardFamily)
      (backward_tower_presentation f) (n ≔ zero., s ≔ s)

def ComparisonFillers : Type ≔ sig (
  forward : AllFillers ForwardFamily,
  backward : AllFillers BackwardFamily )

def fib_total_from_fillers (f : ComparisonFillers) (A B : Type)
  (e : Eqv A B)
  : FibTotal11 A B e
  ≔ (
  cr ≔ Af ↦
    forward_total_from_fillers (f .forward) (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af),
  cl ≔ Bf ↦
    backward_total_from_fillers (f .backward)
      (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf))

def fib_bisim_from_fillers (f : ComparisonFillers) (A B : Type)
  (e : Eqv A B)
  : isBisim (isFibrant A) (isFibrant B) (FibIso A B e)
  ≔ fib_bisim_from_total A B e (fib_total_from_fillers f A B e)

def FibBisimulation : Type
  ≔ (A B : Type) (e : Eqv A B)
    → isBisim (isFibrant A) (isFibrant B) (FibIso A B e)

def fillers_from_fib_bisim (b : FibBisimulation) : ComparisonFillers ≔ (
  forward ≔
    all_fillers_from_total ForwardFamily
      (s ↦
       fib_total_from_bisim (s .A) (s .B) (s .e) (b (s .A) (s .B) (s .e))
       .cr (s .Af)),
  backward ≔
    all_fillers_from_total BackwardFamily
      (s ↦
       fib_total_from_bisim (s .A) (s .B) (s .e) (b (s .A) (s .B) (s .e))
       .cl (s .Bf)))

