import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/hereditary_inhabitance"
import "../examples/backward_cross_selection"
import "../examples/backward_cross_child"
import "../examples/backward_direction_fill"

def BackwardSelectionFamily : ContractibleFamily ≔ (
  base ≔ BackwardChoiceParam,
  fibre ≔ BackwardChoiceFibre,
  contraction ≔ backward_choice_fibre_contr)

def BackwardRequiredParam : Type ≔ sig (
  spec : BackwardSpecState,
  b : BackwardSpecBInput spec )

def backward_required_to_choice (x : BackwardRequiredParam)
  : BackwardChoiceParam
  ≔ (spec ≔ x .spec, a ≔ backward_choice_inverse (x .spec) (x .b))

def backward_required_section (x : BackwardRequiredParam)
  : BackwardChoiceFibre (backward_required_to_choice x)
  ≔ backward_choice_fibre_required (x .spec) (x .b)

def BackwardUniformSelection (n : Dim) (x : CellAt n BackwardRequiredParam)
  : Type
  ≔ (pack_family_n n BackwardSelectionFamily) .fibre
      (pack_base_n n BackwardRequiredParam BackwardSelectionFamily
         backward_required_to_choice x)

def backward_uniform_required (n : Dim)
  (x : CellAt n BackwardRequiredParam)
  : BackwardUniformSelection n x
  ≔ pack_over_n n BackwardRequiredParam BackwardSelectionFamily
      backward_required_to_choice backward_required_section x

def backward_uniform_selected (n : Dim)
  (x : CellAt n BackwardRequiredParam)
  : BackwardUniformSelection n x
  ≔ pack_section_n n BackwardSelectionFamily backward_choice_fibre_selected
      (pack_base_n n BackwardRequiredParam BackwardSelectionFamily
         backward_required_to_choice x)

def backward_uniform_selection_path (n : Dim)
  (x : CellAt n BackwardRequiredParam)
  : eq (BackwardUniformSelection n x) (backward_uniform_required n x)
      (backward_uniform_selected n x)
  ≔ packed_over_path n BackwardRequiredParam BackwardSelectionFamily
      backward_required_to_choice backward_required_section
      backward_choice_fibre_selected x

def backward_uniform_selection_hereditary (n : Dim)
  (x : CellAt n BackwardRequiredParam)
  : Hereditary (BackwardUniformSelection n x)
  ≔ packed_hereditary n BackwardSelectionFamily
      (pack_base_n n BackwardRequiredParam BackwardSelectionFamily
         backward_required_to_choice x)

{` Conversion checks against the actual XVI row and grid types. `}
def backward_row_cell (r : BackwardChoiceRowParam)
  : Cell BackwardChoiceParam
  ≔ (lo ≔ r .p0, hi ≔ r .p1, mid ≔ r .p2)

def backward_grid_cell (r0 r1 : BackwardChoiceRowParam)
  (r2 : Br BackwardChoiceRowParam r0 r1)
  : Cell (Cell BackwardChoiceParam)
  ≔ (
  lo ≔ backward_row_cell r0,
  hi ≔ backward_row_cell r1,
  mid ≔ rel backward_row_cell r2)

def backward_row_family_law (r : BackwardChoiceRowParam)
  : eq Type (BackwardChoiceRow r)
      ((pack_family_n (suc. zero.) BackwardSelectionFamily) .fibre
         (backward_row_cell r))
  ≔ rfl.

def backward_grid_family_law (r0 r1 : BackwardChoiceRowParam)
  (r2 : Br BackwardChoiceRowParam r0 r1)
  : eq Type (BackwardChoiceGrid r0 r1 r2)
      ((pack_family_n (suc. (suc. zero.)) BackwardSelectionFamily) .fibre
         (backward_grid_cell r0 r1 r2))
  ≔ rfl.
