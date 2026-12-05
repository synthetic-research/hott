import "outer_fragment"
import "contraction"
import "transfer"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "fresh_boundary"
import "boundary_decoration"
import "parameter_factor"
import "comparison_tower"
import "fresh_child_uniform"
import "fresh_local_probes"
import "fresh_reverse_alignment"
import "fresh_first_factor"
import "backward_step"
import "back_direction_fill"
import "back_cross_child"
import "back_cross_selection"

{` At a concrete square depth, the new direct decorated evaluator
computes the same entire child boundary as XIX. `}
def back_direct_square_law
  (x : Cell ((boundary_n (suc. (suc. zero.)) BackwardFamily) .base))
  (p : FreshParam (suc. (suc. zero.)) BackwardFamily BackwardFreshInput x)
  : eq ((boundary_n (suc. (suc. zero.)) BackwardFamily) .base)
      (dec_eval (suc. (suc. zero.)) BackComplete BackwardFamily
         BackwardFreshInput backward_child_map
         (BackFreshBase (suc. (suc. zero.)) x) p)
      (backward_fresh_child (suc. (suc. zero.)) x p)
  ≔ rfl.

{` Fixed-first equality is judgmental at depth two even for arbitrary
compatible selections, although the indexed theorem uses outer paths. `}
def back_fixed_first_square_law
  (x : Cell ((boundary_n (suc. (suc. zero.)) BackwardFamily) .base))
  (a : BackFreshA (suc. (suc. zero.)) x)
  (u : BackFreshPick (suc. (suc. zero.)) x a)
  : eq ((boundary_n (suc. (suc. zero.)) FibrancyFamily) .base)
      (back_first_state (suc. (suc. zero.))
         (back_direct_child (suc. (suc. zero.)) x a u))
      (back_fixed_first (suc. (suc. zero.)) x a)
  ≔ rfl.
