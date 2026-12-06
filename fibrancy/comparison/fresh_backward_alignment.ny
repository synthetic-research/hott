import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/parameter_selection"
import "comparison_tower"
import "backward"
import "../examples/backward_direction_fill"
import "../examples/backward_cross_child"
import "../examples/backward_cross_selection"
import "fresh_child_uniform"

def BackwardComplete : Family ≔ CompleteFamily BackwardFamily

def BackwardAParam (s : BackwardComplete .base) : Type
  ≔ BackwardSpecAInput (backward_cell_spec s)

def BackwardBParam (s : BackwardComplete .base) : Type
  ≔ BackwardSpecBInput (backward_cell_spec s)

def backward_param_inverse (s : BackwardComplete .base)
  (b : BackwardBParam s)
  : BackwardAParam s
  ≔ backward_choice_inverse (backward_cell_spec s) b

def BackwardParamPick (s : BackwardComplete .base) (a : BackwardAParam s)
  : Type
  ≔ BackwardChoiceFibre (spec ≔ backward_cell_spec s, a ≔ a)

def backward_param_contr (s : BackwardComplete .base)
  (a : BackwardAParam s)
  : Contr (BackwardParamPick s a)
  ≔ backward_choice_fibre_contr (spec ≔ backward_cell_spec s, a ≔ a)

def backward_param_required (s : BackwardComplete .base)
  (b : BackwardBParam s)
  : BackwardParamPick s (backward_param_inverse s b)
  ≔ backward_choice_fibre_required (backward_cell_spec s) b

def backward_param_selected (s : BackwardComplete .base)
  (a : BackwardAParam s)
  : BackwardParamPick s a
  ≔ backward_choice_fibre_selected (spec ≔ backward_cell_spec s, a ≔ a)

def backward_param_choice (s : BackwardComplete .base)
  (a : BackwardAParam s) (u : BackwardParamPick s a)
  : BackwardFreshInput s
  ≔ backward_choice_from_fibre (spec ≔ backward_cell_spec s, a ≔ a) u

def backward_param_a (s : BackwardComplete .base)
  (d : BackwardFreshInput s)
  : BackwardAParam s
  ≔ d .a

def backward_param_a_law (s : BackwardComplete .base)
  (a : BackwardAParam s) (u : BackwardParamPick s a)
  : eq (BackwardAParam s)
      (backward_param_a s (backward_param_choice s a u)) a
  ≔ rfl.

{` Work over the exact base used by fresh_param_boundary, not an
independently repacked grid with possibly different orientation. `}
def BackwardFreshBase (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  : (boundary_n n BackwardComplete) .base
  ≔ interchange_n n BackwardFamily .base x

def BackwardFreshA (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  : Type
  ≔ FreshParam n BackwardFamily BackwardAParam x

def BackwardFreshB (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  : Type
  ≔ FreshParam n BackwardFamily BackwardBParam x

def backward_fresh_inverse (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  : BackwardFreshA n x
  ≔ param_map_n n BackwardComplete BackwardBParam BackwardAParam
      backward_param_inverse (BackwardFreshBase n x) b

def BackwardFreshPick (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  : Type
  ≔ ParamLift n BackwardComplete BackwardAParam BackwardParamPick
      (BackwardFreshBase n x) a

def backward_fresh_pick_contr (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  : Contr (BackwardFreshPick n x a)
  ≔ param_lift_contr n BackwardComplete BackwardAParam BackwardParamPick
      backward_param_contr (BackwardFreshBase n x) a

def backward_fresh_required (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  : BackwardFreshPick n x (backward_fresh_inverse n x b)
  ≔ param_lift_over n BackwardComplete BackwardBParam BackwardAParam
      BackwardParamPick backward_param_inverse backward_param_required
      (BackwardFreshBase n x) b

def backward_fresh_selected (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  : BackwardFreshPick n x a
  ≔ param_lift_section n BackwardComplete BackwardAParam BackwardParamPick
      backward_param_selected (BackwardFreshBase n x) a

def backward_fresh_choice (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  (u : BackwardFreshPick n x a)
  : FreshParam n BackwardFamily BackwardFreshInput x
  ≔ param_lift_map n BackwardComplete BackwardAParam BackwardFreshInput
      BackwardParamPick backward_param_choice (BackwardFreshBase n x) a u

def backward_fresh_choice_a (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  (u : BackwardFreshPick n x a)
  : eq (BackwardFreshA n x)
      (param_map_n n BackwardComplete BackwardFreshInput BackwardAParam
         backward_param_a (BackwardFreshBase n x)
         (backward_fresh_choice n x a u)) a
  ≔ param_lift_projection n BackwardComplete BackwardAParam
      BackwardFreshInput BackwardParamPick backward_param_choice
      backward_param_a backward_param_a_law (BackwardFreshBase n x) a u

def backward_fresh_pick_path (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  : eq (BackwardFreshPick n x (backward_fresh_inverse n x b))
      (backward_fresh_required n x b)
      (backward_fresh_selected n x (backward_fresh_inverse n x b))
  ≔
  let a ≔ backward_fresh_inverse n x b in
  let U ≔ BackwardFreshPick n x a in
  let c ≔ backward_fresh_pick_contr n x a in
  let u ≔ backward_fresh_required n x b in
  let v ≔ backward_fresh_selected n x a in
  eq.cat U u (c .centre) v (c .contract u)
    (eq.inv U v (c .centre) (c .contract v))

def backward_fresh_selected_child (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  (u : BackwardFreshPick n x a)
  : (boundary_n n BackwardFamily) .base
  ≔ backward_fresh_child n x (backward_fresh_choice n x a u)

def backward_fresh_child_path (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  : eq ((boundary_n n BackwardFamily) .base)
      (backward_fresh_selected_child n x (backward_fresh_inverse n x b)
         (backward_fresh_required n x b))
      (backward_fresh_selected_child n x (backward_fresh_inverse n x b)
         (backward_fresh_selected n x (backward_fresh_inverse n x b)))
  ≔
  let a ≔ backward_fresh_inverse n x b in
  outer.ap (BackwardFreshPick n x a) ((boundary_n n BackwardFamily) .base)
    (backward_fresh_selected_child n x a) (backward_fresh_required n x b)
    (backward_fresh_selected n x a) (backward_fresh_pick_path n x b)

{` Recover the actual required B grid and reflexivity paths, not just
an arbitrary grid over the same A data. `}
def backward_fresh_required_grid_law (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  : eq (FreshParam n BackwardFamily BackwardFreshInput x)
      (backward_fresh_choice n x (backward_fresh_inverse n x b)
         (backward_fresh_required n x b))
      (param_map_n n BackwardComplete BackwardBParam BackwardFreshInput
         (s b ↦ backward_choice_required (backward_cell_spec s) b)
         (BackwardFreshBase n x) b)
  ≔ param_lift_over_map_law n BackwardComplete BackwardBParam
      BackwardAParam BackwardFreshInput BackwardParamPick
      backward_param_inverse backward_param_required backward_param_choice
      (BackwardFreshBase n x) b

def backward_fresh_selected_grid_law (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  : eq (FreshParam n BackwardFamily BackwardFreshInput x)
      (backward_fresh_choice n x a (backward_fresh_selected n x a))
      (param_map_n n BackwardComplete BackwardAParam BackwardFreshInput
         (s a ↦ backward_choice_selected (backward_cell_spec s) a)
         (BackwardFreshBase n x) a)
  ≔ param_lift_section_map_law n BackwardComplete BackwardAParam
      BackwardFreshInput BackwardParamPick backward_param_selected
      backward_param_choice (BackwardFreshBase n x) a
