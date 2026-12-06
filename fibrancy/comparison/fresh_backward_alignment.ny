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

def BackComplete : Family ≔ CompleteFamily BackwardFamily

def BackAParam (s : BackComplete .base) : Type
  ≔ BackSpecAInput (back_cell_spec s)

def BackBParam (s : BackComplete .base) : Type
  ≔ BackSpecBInput (back_cell_spec s)

def back_param_inverse (s : BackComplete .base) (b : BackBParam s)
  : BackAParam s
  ≔ back_choice_inverse (back_cell_spec s) b

def BackParamPick (s : BackComplete .base) (a : BackAParam s) : Type
  ≔ BackChoiceFibre (spec ≔ back_cell_spec s, a ≔ a)

def back_param_contr (s : BackComplete .base) (a : BackAParam s)
  : Contr (BackParamPick s a)
  ≔ back_choice_fibre_contr (spec ≔ back_cell_spec s, a ≔ a)

def back_param_required (s : BackComplete .base) (b : BackBParam s)
  : BackParamPick s (back_param_inverse s b)
  ≔ back_choice_fibre_required (back_cell_spec s) b

def back_param_selected (s : BackComplete .base) (a : BackAParam s)
  : BackParamPick s a
  ≔ back_choice_fibre_selected (spec ≔ back_cell_spec s, a ≔ a)

def back_param_choice (s : BackComplete .base) (a : BackAParam s)
  (u : BackParamPick s a)
  : BackwardFreshInput s
  ≔ back_choice_from_fibre (spec ≔ back_cell_spec s, a ≔ a) u

def back_param_a (s : BackComplete .base) (d : BackwardFreshInput s)
  : BackAParam s
  ≔ d .a

def back_param_a_law (s : BackComplete .base) (a : BackAParam s)
  (u : BackParamPick s a)
  : eq (BackAParam s) (back_param_a s (back_param_choice s a u)) a
  ≔ rfl.

{` Work over the exact base used by fresh_param_boundary, not an
independently repacked grid with possibly different orientation. `}
def BackFreshBase (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  : (boundary_n n BackComplete) .base
  ≔ interchange_n n BackwardFamily .base x

def BackFreshA (n : Dim) (x : Cell ((boundary_n n BackwardFamily) .base))
  : Type
  ≔ FreshParam n BackwardFamily BackAParam x

def BackFreshB (n : Dim) (x : Cell ((boundary_n n BackwardFamily) .base))
  : Type
  ≔ FreshParam n BackwardFamily BackBParam x

def back_fresh_inverse (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackFreshB n x)
  : BackFreshA n x
  ≔ param_map_n n BackComplete BackBParam BackAParam back_param_inverse
      (BackFreshBase n x) b

def BackFreshPick (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  : Type
  ≔ ParamLift n BackComplete BackAParam BackParamPick (BackFreshBase n x) a

def back_fresh_pick_contr (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  : Contr (BackFreshPick n x a)
  ≔ param_lift_contr n BackComplete BackAParam BackParamPick
      back_param_contr (BackFreshBase n x) a

def back_fresh_required (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackFreshB n x)
  : BackFreshPick n x (back_fresh_inverse n x b)
  ≔ param_lift_over n BackComplete BackBParam BackAParam BackParamPick
      back_param_inverse back_param_required (BackFreshBase n x) b

def back_fresh_selected (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  : BackFreshPick n x a
  ≔ param_lift_section n BackComplete BackAParam BackParamPick
      back_param_selected (BackFreshBase n x) a

def back_fresh_choice (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  (u : BackFreshPick n x a)
  : FreshParam n BackwardFamily BackwardFreshInput x
  ≔ param_lift_map n BackComplete BackAParam BackwardFreshInput
      BackParamPick back_param_choice (BackFreshBase n x) a u

def back_fresh_choice_a (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  (u : BackFreshPick n x a)
  : eq (BackFreshA n x)
      (param_map_n n BackComplete BackwardFreshInput BackAParam
         back_param_a (BackFreshBase n x) (back_fresh_choice n x a u)) a
  ≔ param_lift_projection n BackComplete BackAParam BackwardFreshInput
      BackParamPick back_param_choice back_param_a back_param_a_law
      (BackFreshBase n x) a u

def back_fresh_pick_path (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackFreshB n x)
  : eq (BackFreshPick n x (back_fresh_inverse n x b))
      (back_fresh_required n x b)
      (back_fresh_selected n x (back_fresh_inverse n x b))
  ≔
  let a ≔ back_fresh_inverse n x b in
  let U ≔ BackFreshPick n x a in
  let c ≔ back_fresh_pick_contr n x a in
  let u ≔ back_fresh_required n x b in
  let v ≔ back_fresh_selected n x a in
  eq.cat U u (c .centre) v (c .contract u)
    (eq.inv U v (c .centre) (c .contract v))

def back_fresh_selected_child (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  (u : BackFreshPick n x a)
  : (boundary_n n BackwardFamily) .base
  ≔ backward_fresh_child n x (back_fresh_choice n x a u)

def back_fresh_child_path (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackFreshB n x)
  : eq ((boundary_n n BackwardFamily) .base)
      (back_fresh_selected_child n x (back_fresh_inverse n x b)
         (back_fresh_required n x b))
      (back_fresh_selected_child n x (back_fresh_inverse n x b)
         (back_fresh_selected n x (back_fresh_inverse n x b)))
  ≔
  let a ≔ back_fresh_inverse n x b in
  outer.ap (BackFreshPick n x a) ((boundary_n n BackwardFamily) .base)
    (back_fresh_selected_child n x a) (back_fresh_required n x b)
    (back_fresh_selected n x a) (back_fresh_pick_path n x b)

{` Recover the actual required B grid and reflexivity paths, not just
an arbitrary grid over the same A data. `}
def back_fresh_required_grid_law (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackFreshB n x)
  : eq (FreshParam n BackwardFamily BackwardFreshInput x)
      (back_fresh_choice n x (back_fresh_inverse n x b)
         (back_fresh_required n x b))
      (param_map_n n BackComplete BackBParam BackwardFreshInput
         (s b ↦ back_choice_required (back_cell_spec s) b)
         (BackFreshBase n x) b)
  ≔ param_lift_over_map_law n BackComplete BackBParam BackAParam
      BackwardFreshInput BackParamPick back_param_inverse
      back_param_required back_param_choice (BackFreshBase n x) b

def back_fresh_selected_grid_law (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  : eq (FreshParam n BackwardFamily BackwardFreshInput x)
      (back_fresh_choice n x a (back_fresh_selected n x a))
      (param_map_n n BackComplete BackAParam BackwardFreshInput
         (s a ↦ back_choice_selected (back_cell_spec s) a)
         (BackFreshBase n x) a)
  ≔ param_lift_section_map_law n BackComplete BackAParam BackwardFreshInput
      BackParamPick back_param_selected back_param_choice
      (BackFreshBase n x) a
