import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/parameter_factor"
import "../comparison/comparison_tower"
import "../comparison/fresh_child_uniform"
import "fresh_local_probes"
import "../comparison/fresh_backward_alignment"
import "../comparison/fresh_first_factor"
import "../comparison/backward"
import "../examples/backward_direction_fill"
import "../examples/backward_cross_child"
import "../examples/backward_cross_selection"

{` At a concrete square depth, the new direct decorated evaluator
computes the same entire child boundary as XIX. `}
def backward_direct_square_law
  (x : Cell ((boundary_n (suc. (suc. zero.)) BackwardFamily) .base))
  (p : FreshParam (suc. (suc. zero.)) BackwardFamily BackwardFreshInput x)
  : eq ((boundary_n (suc. (suc. zero.)) BackwardFamily) .base)
      (dec_eval (suc. (suc. zero.)) BackwardComplete BackwardFamily
         BackwardFreshInput backward_child_map
         (BackwardFreshBase (suc. (suc. zero.)) x) p)
      (backward_fresh_child (suc. (suc. zero.)) x p)
  ≔ rfl.

{` Fixed-first equality is judgmental at depth two even for arbitrary
compatible selections, although the indexed theorem uses outer paths. `}
def backward_fixed_first_square_law
  (x : Cell ((boundary_n (suc. (suc. zero.)) BackwardFamily) .base))
  (a : BackwardFreshA (suc. (suc. zero.)) x)
  (u : BackwardFreshPick (suc. (suc. zero.)) x a)
  : eq ((boundary_n (suc. (suc. zero.)) FibrancyFamily) .base)
      (backward_first_state (suc. (suc. zero.))
         (backward_direct_child (suc. (suc. zero.)) x a u))
      (backward_fixed_first (suc. (suc. zero.)) x a)
  ≔ rfl.
