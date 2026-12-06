import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "backward_specs"
import "identity_comparison"
import "comparison_observations"
import "comparison_endpoint_replacement"
import "self_cancellation"
import "forward"
import "backward"

{` With a common prescribed boundary, both first bridges are fixed.
The raw cancellation has self-cancellation codes on its endpoints. `}
def forward_self_comparison (s : ForwardState) (u : ForwardFibre s)
  : Comparison (IdentityComparisonState (s .B) (u .fst) (u .fst))
  ≔ comparison_common_source (s .A) (s .B) (s .e) (s .Af) (u .fst) (u .fst)
      (u .snd) (u .snd)

def forward_self_comparison_obs (s : ForwardState) (u : ForwardFibre s)
  : ComparisonObsEq (IdentityComparisonState (s .B) (u .fst) (u .fst))
      (forward_self_comparison s u) (comparison_refl (s .B) (u .fst))
  ≔ common_source_self_obs (s .A) (s .B) (s .e) (s .Af) (u .fst) (u .snd)

def forward_raw_identity_comparison (r : ForwardBoundary)
  (w v : ForwardBoundaryFibre r)
  : Br FibrancyComparison (r .s2 .B) (r .s2 .B) (rel id_eqv (r .s2 .B))
      (w .fst) (v .fst) (forward_self_comparison (r .s0) (r .z0))
      (forward_self_comparison (r .s1) (r .z1))
  ≔ rel comparison_common_source (r .s2 .A) (r .s2 .B) (r .s2 .e)
      (r .s2 .Af) (w .fst) (v .fst) (w .snd) (v .snd)

{` Replace only the endpoint identity codes. The independently given
first bridges w.fst and v.fst and the mathematical bridge are fixed. `}
def forward_relative_identity_comparison (r : ForwardBoundary)
  (w v : ForwardBoundaryFibre r)
  : Br FibrancyComparison (r .s2 .B) (r .s2 .B) (rel id_eqv (r .s2 .B))
      (w .fst) (v .fst) (comparison_refl (r .s0 .B) (r .z0 .fst))
      (comparison_refl (r .s1 .B) (r .z1 .fst))
  ≔ replace_comparison_endpoints
      (IdentityComparisonState (r .s0 .B) (r .z0 .fst) (r .z0 .fst))
      (IdentityComparisonState (r .s1 .B) (r .z1 .fst) (r .z1 .fst))
      (rel IdentityComparisonState (r .s2 .B) (w .fst) (v .fst))
      (forward_self_comparison (r .s0) (r .z0))
      (forward_self_comparison (r .s1) (r .z1))
      (comparison_refl (r .s0 .B) (r .z0 .fst))
      (comparison_refl (r .s1 .B) (r .z1 .fst))
      (forward_self_comparison_obs (r .s0) (r .z0))
      (forward_self_comparison_obs (r .s1) (r .z1))
      (forward_raw_identity_comparison r w v)

{` Reverse orientation: the identity comparison points from the new source
fibrancy witness to the old one, as in precomposition. `}
def backward_self_comparison (s : BackwardState) (u : BackwardFibre s)
  : Comparison (IdentityComparisonState (s .A) (u .fst) (u .fst))
  ≔ comparison_common_target (s .A) (s .B) (s .e) (u .fst) (u .fst) (s .Bf)
      (u .snd) (u .snd)

def backward_self_comparison_obs (s : BackwardState) (u : BackwardFibre s)
  : ComparisonObsEq (IdentityComparisonState (s .A) (u .fst) (u .fst))
      (backward_self_comparison s u) (comparison_refl (s .A) (u .fst))
  ≔ common_target_self_obs (s .A) (s .B) (s .e) (u .fst) (s .Bf) (u .snd)

def backward_raw_identity_comparison (r : BackwardBoundary)
  (w v : BackwardBoundaryFibre r)
  : Br FibrancyComparison (r .s2 .A) (r .s2 .A) (rel id_eqv (r .s2 .A))
      (v .fst) (w .fst) (backward_self_comparison (r .s0) (r .z0))
      (backward_self_comparison (r .s1) (r .z1))
  ≔ rel comparison_common_target (r .s2 .A) (r .s2 .B) (r .s2 .e) (v .fst)
      (w .fst) (r .s2 .Bf) (v .snd) (w .snd)

def backward_relative_identity_comparison (r : BackwardBoundary)
  (w v : BackwardBoundaryFibre r)
  : Br FibrancyComparison (r .s2 .A) (r .s2 .A) (rel id_eqv (r .s2 .A))
      (v .fst) (w .fst) (comparison_refl (r .s0 .A) (r .z0 .fst))
      (comparison_refl (r .s1 .A) (r .z1 .fst))
  ≔ replace_comparison_endpoints
      (IdentityComparisonState (r .s0 .A) (r .z0 .fst) (r .z0 .fst))
      (IdentityComparisonState (r .s1 .A) (r .z1 .fst) (r .z1 .fst))
      (rel IdentityComparisonState (r .s2 .A) (v .fst) (w .fst))
      (backward_self_comparison (r .s0) (r .z0))
      (backward_self_comparison (r .s1) (r .z1))
      (comparison_refl (r .s0 .A) (r .z0 .fst))
      (comparison_refl (r .s1 .A) (r .z1 .fst))
      (backward_self_comparison_obs (r .s0) (r .z0))
      (backward_self_comparison_obs (r .s1) (r .z1))
      (backward_raw_identity_comparison r w v)
