import "../foundations/outer_fragment"
import "../comparison/forward"

def bad_forward_eta (r : ForwardBoundary) (z : ForwardBoundaryFibre r) : eq (ForwardBoundaryFibre r) (assemble_forward_observations r (forward_observations r z)) z ≔ rfl.
