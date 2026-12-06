import "../foundations/outer_fragment"
import "../obstructions/root_eta"
import "../obstructions/joint_projection_obstruction"
import "../obstructions/marked_axis_probes"

{` At the pinned compiler revision, the named bad square's
permuted projection remains neutral. This is a conversion
regression, not a mathematical negation of the equation. `}
def bad_named_square_fresh
  : eq SquareFreshType (square_fresh_value fresh_bad)
      (sig (x .ungel : Empty))
  ≔ rfl.
