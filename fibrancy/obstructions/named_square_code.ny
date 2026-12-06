import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "root_eta"
import "joint_projection_obstruction"
import "marked_axis_probes"

{` Use one shared canonical type declaration, not two
generative occurrences of the same sig syntax. `}
def NamedEmptySquare
  : Type⁽ᵖᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾
  ≔ sig (x .ungel : Empty)

def named_empty_fresh_square : Square ≔ [
| .root.1 ↦ rel Unit
| .root.2 ↦ rel Unit
| .root.p ↦ NamedEmptySquare]

{` Test the same named code through the higher observer.
The generic degeneration equation is already available;
this experiment specifically tests closed computation. `}
def named_empty_fresh_compute
  : eq SquareFreshType (square_fresh_value named_empty_fresh_square)
      NamedEmptySquare
  ≔ rfl.

{` Use the explicit higher universe, not a type alias in the
motive. Do not assume either a general eta or code extensionality. `}
def named_empty_fresh_discriminate
  (p : eq (Type⁽ᵖᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾)
        (square_fresh_value fresh_good) (square_fresh_value named_empty_fresh_square))
  : Empty
  ≔
  let v : rel Unit () () ≔ () in
  (outer.tr (Type⁽ᵖᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾)
      (Q ↦ Q v v v v) (square_fresh_value fresh_good)
      (square_fresh_value named_empty_fresh_square) p ()) .ungel
