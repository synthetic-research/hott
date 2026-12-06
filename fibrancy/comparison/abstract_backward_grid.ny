import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/parameter_selection"
import "../boundary/direct_fresh_axes"
import "../boundary/direct_fresh_parameters"
import "abstract_backward_family"

def AbstractBackwardGridBase (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  : (boundary_n n AbstractBackwardComplete) .base
  ≔ direct_interchange n AbstractBackwardFamily .base x

def AbstractBackwardGridA (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  : Type
  ≔ DirectFreshParam n AbstractBackwardFamily AbstractBackwardA x

def AbstractBackwardGridB (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  : Type
  ≔ DirectFreshParam n AbstractBackwardFamily AbstractBackwardB x

def AbstractBackwardGridPick (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x)
  : Type
  ≔ ParamLift n AbstractBackwardComplete AbstractBackwardA
      AbstractBackwardPick (AbstractBackwardGridBase n x) a

def abstract_backward_grid_inverse (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : AbstractBackwardGridA n x
  ≔ param_map_n n AbstractBackwardComplete AbstractBackwardB
      AbstractBackwardA abstract_backward_inverse
      (AbstractBackwardGridBase n x) b

def abstract_backward_grid_required (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : AbstractBackwardGridPick n x (abstract_backward_grid_inverse n x b)
  ≔ param_lift_over n AbstractBackwardComplete AbstractBackwardB
      AbstractBackwardA AbstractBackwardPick abstract_backward_inverse
      abstract_backward_required (AbstractBackwardGridBase n x) b

def abstract_backward_grid_selected (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x)
  : AbstractBackwardGridPick n x a
  ≔ param_lift_section n AbstractBackwardComplete AbstractBackwardA
      AbstractBackwardPick abstract_backward_selected
      (AbstractBackwardGridBase n x) a

def abstract_backward_grid_path (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : eq
      (AbstractBackwardGridPick n x (abstract_backward_grid_inverse n x b))
      (abstract_backward_grid_required n x b)
      (abstract_backward_grid_selected n x
         (abstract_backward_grid_inverse n x b))
  ≔
  let a ≔ abstract_backward_grid_inverse n x b in
  let U ≔ AbstractBackwardGridPick n x a in
  let c
    ≔ param_lift_contr n AbstractBackwardComplete AbstractBackwardA
        AbstractBackwardPick abstract_backward_pick_contr
        (AbstractBackwardGridBase n x) a in
  let u ≔ abstract_backward_grid_required n x b in
  let v ≔ abstract_backward_grid_selected n x a in
  eq.cat U u (c .centre) v (c .contract u)
    (eq.inv U v (c .centre) (c .contract v))

def abstract_backward_grid_choice (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x) (u : AbstractBackwardGridPick n x a)
  : DirectFreshParam n AbstractBackwardFamily AbstractBackwardChoice x
  ≔ param_lift_map n AbstractBackwardComplete AbstractBackwardA
      AbstractBackwardChoice AbstractBackwardPick abstract_backward_choice
      (AbstractBackwardGridBase n x) a u

def abstract_backward_grid_child (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x) (u : AbstractBackwardGridPick n x a)
  : (boundary_n n AbstractBackwardFamily) .base
  ≔ direct_fresh_param_boundary n AbstractBackwardFamily
      AbstractBackwardFamily AbstractBackwardChoice
      abstract_backward_child_map x (abstract_backward_grid_choice n x a u)
