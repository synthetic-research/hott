import "../foundations/outer_fragment"
import "../comparison/backward"

def bad_backward_eta (r : BackwardBoundary) (z : BackwardBoundaryFibre r) : eq (BackwardBoundaryFibre r) (assemble_backward_observations r (backward_observations r z)) z ≔ rfl.
