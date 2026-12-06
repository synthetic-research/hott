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

def AbstractBackGridBase (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  : (boundary_n n AbstractBackComplete) .base
  ≔ direct_interchange n AbstractBackwardFamily .base x

def AbstractBackGridA (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  : Type
  ≔ DirectFreshParam n AbstractBackwardFamily AbstractBackA x

def AbstractBackGridB (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  : Type
  ≔ DirectFreshParam n AbstractBackwardFamily AbstractBackB x

def AbstractBackGridPick (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x)
  : Type
  ≔ ParamLift n AbstractBackComplete AbstractBackA AbstractBackPick
      (AbstractBackGridBase n x) a

def abstract_back_grid_inverse (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackGridB n x)
  : AbstractBackGridA n x
  ≔ param_map_n n AbstractBackComplete AbstractBackB AbstractBackA
      abstract_back_inverse (AbstractBackGridBase n x) b

def abstract_back_grid_required (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackGridB n x)
  : AbstractBackGridPick n x (abstract_back_grid_inverse n x b)
  ≔ param_lift_over n AbstractBackComplete AbstractBackB AbstractBackA
      AbstractBackPick abstract_back_inverse abstract_back_required
      (AbstractBackGridBase n x) b

def abstract_back_grid_selected (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x)
  : AbstractBackGridPick n x a
  ≔ param_lift_section n AbstractBackComplete AbstractBackA
      AbstractBackPick abstract_back_selected (AbstractBackGridBase n x) a

def abstract_back_grid_path (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackGridB n x)
  : eq (AbstractBackGridPick n x (abstract_back_grid_inverse n x b))
      (abstract_back_grid_required n x b)
      (abstract_back_grid_selected n x (abstract_back_grid_inverse n x b))
  ≔
  let a ≔ abstract_back_grid_inverse n x b in
  let U ≔ AbstractBackGridPick n x a in
  let c
    ≔ param_lift_contr n AbstractBackComplete AbstractBackA
        AbstractBackPick abstract_back_pick_contr
        (AbstractBackGridBase n x) a in
  let u ≔ abstract_back_grid_required n x b in
  let v ≔ abstract_back_grid_selected n x a in
  eq.cat U u (c .centre) v (c .contract u)
    (eq.inv U v (c .centre) (c .contract v))

def abstract_back_grid_choice (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x) (u : AbstractBackGridPick n x a)
  : DirectFreshParam n AbstractBackwardFamily AbstractBackChoice x
  ≔ param_lift_map n AbstractBackComplete AbstractBackA AbstractBackChoice
      AbstractBackPick abstract_back_choice (AbstractBackGridBase n x) a u

def abstract_back_grid_child (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x) (u : AbstractBackGridPick n x a)
  : (boundary_n n AbstractBackwardFamily) .base
  ≔ direct_fresh_param_boundary n AbstractBackwardFamily
      AbstractBackwardFamily AbstractBackChoice abstract_back_child_map x
      (abstract_back_grid_choice n x a u)
