import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/hereditary_inhabitance"
import "../examples/backward_cross_selection"
import "../examples/backward_cross_child"
import "../examples/backward_direction_fill"

def BackSelectionFamily : ContractibleFamily ≔ (
  base ≔ BackChoiceParam,
  fibre ≔ BackChoiceFibre,
  contraction ≔ back_choice_fibre_contr)

def BackRequiredParam : Type ≔ sig (
  spec : BackSpecState,
  b : BackSpecBInput spec )

def back_required_to_choice (x : BackRequiredParam) : BackChoiceParam ≔ (
  spec ≔ x .spec,
  a ≔ back_choice_inverse (x .spec) (x .b))

def back_required_section (x : BackRequiredParam)
  : BackChoiceFibre (back_required_to_choice x)
  ≔ back_choice_fibre_required (x .spec) (x .b)

def BackUniformSelection (n : Dim) (x : CellN n BackRequiredParam) : Type
  ≔ (pack_family_n n BackSelectionFamily) .fibre
      (pack_base_n n BackRequiredParam BackSelectionFamily
         back_required_to_choice x)

def back_uniform_required (n : Dim) (x : CellN n BackRequiredParam)
  : BackUniformSelection n x
  ≔ pack_over_n n BackRequiredParam BackSelectionFamily
      back_required_to_choice back_required_section x

def back_uniform_selected (n : Dim) (x : CellN n BackRequiredParam)
  : BackUniformSelection n x
  ≔ pack_section_n n BackSelectionFamily back_choice_fibre_selected
      (pack_base_n n BackRequiredParam BackSelectionFamily
         back_required_to_choice x)

def back_uniform_selection_path (n : Dim) (x : CellN n BackRequiredParam)
  : eq (BackUniformSelection n x) (back_uniform_required n x)
      (back_uniform_selected n x)
  ≔ packed_over_path n BackRequiredParam BackSelectionFamily
      back_required_to_choice back_required_section
      back_choice_fibre_selected x

def back_uniform_selection_total (n : Dim) (x : CellN n BackRequiredParam)
  : Total (BackUniformSelection n x)
  ≔ packed_total n BackSelectionFamily
      (pack_base_n n BackRequiredParam BackSelectionFamily
         back_required_to_choice x)

{` Conversion checks against the actual XVI row and grid types. `}
def back_row_cell (r : BackChoiceRowParam) : Cell BackChoiceParam ≔ (
  lo ≔ r .p0,
  hi ≔ r .p1,
  mid ≔ r .p2)

def back_grid_cell (r0 r1 : BackChoiceRowParam)
  (r2 : Br BackChoiceRowParam r0 r1)
  : Cell (Cell BackChoiceParam)
  ≔ (
  lo ≔ back_row_cell r0,
  hi ≔ back_row_cell r1,
  mid ≔ rel back_row_cell r2)

def back_row_family_law (r : BackChoiceRowParam)
  : eq Type (BackChoiceRow r)
      ((pack_family_n (suc. zero.) BackSelectionFamily) .fibre
         (back_row_cell r))
  ≔ rfl.

def back_grid_family_law (r0 r1 : BackChoiceRowParam)
  (r2 : Br BackChoiceRowParam r0 r1)
  : eq Type (BackChoiceGrid r0 r1 r2)
      ((pack_family_n (suc. (suc. zero.)) BackSelectionFamily) .fibre
         (back_grid_cell r0 r1 r2))
  ≔ rfl.
