import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../comparison/backward_specs"
import "../comparison/identity_comparison"
import "../comparison/comparison_composition"
import "../comparison/comparison_observations"
import "../comparison/comparison_endpoint_replacement"
import "../comparison/forward"
import "../comparison/backward"
import "../comparison/comparison_tower"
import "../comparison/replacement_families"

{` Present method conversion is checked against arbitrary actual
endpoint codes and their supplied observational equalities. `}
def replace_right_law (s0 s1 : ComparisonState)
  (s2 : Br ComparisonState s0 s1) (u0 : Comparison s0) (u1 : Comparison s1)
  (v0 : Comparison s0) (v1 : Comparison s1) (h0 : ComparisonObsEq s0 u0 v0)
  (h1 : ComparisonObsEq s1 u1 v1) (w : Br Comparison s2 u0 u1) (a : s0 .A)
  : eq (ComparisonRightObs s0 s1 s2 a)
      (comparison_right_obs s0 s1 s2 v0 v1
         (replace_comparison_endpoints s0 s1 s2 u0 u1 v0 v1 h0 h1 w) a)
      (comparison_right_obs s0 s1 s2 u0 u1 w a)
  ≔ rfl.

def replace_left_law (s0 s1 : ComparisonState)
  (s2 : Br ComparisonState s0 s1) (u0 : Comparison s0) (u1 : Comparison s1)
  (v0 : Comparison s0) (v1 : Comparison s1) (h0 : ComparisonObsEq s0 u0 v0)
  (h1 : ComparisonObsEq s1 u1 v1) (w : Br Comparison s2 u0 u1) (a : s1 .A)
  : eq (ComparisonLeftObs s0 s1 s2 a)
      (comparison_left_obs s0 s1 s2 v0 v1
         (replace_comparison_endpoints s0 s1 s2 u0 u1 v0 v1 h0 h1 w) a)
      (comparison_left_obs s0 s1 s2 u0 u1 w a)
  ≔ rfl.

def replace_child_law (s0 s1 : ComparisonState)
  (s2 : Br ComparisonState s0 s1) (u0 : Comparison s0) (u1 : Comparison s1)
  (v0 : Comparison s0) (v1 : Comparison s1) (h0 : ComparisonObsEq s0 u0 v0)
  (h1 : ComparisonObsEq s1 u1 v1) (w : Br Comparison s2 u0 u1) (b0 : s0 .B)
  (b1 : s1 .B)
  : eq (Comparison (comparison_child_state s0 s1 s2 b0 b1))
      ((replace_comparison_endpoints s0 s1 s2 u0 u1 v0 v1 h0 h1 w) .id b0
         b1) (w .id b0 b1)
  ≔ rfl.

{` The replacement produces an actual bridge between a composed code
and the original; no outer eta or whole-code equality is needed. `}
def post_unit_bridge (s : ComparisonState) (w : Comparison s)
  : Br Comparison (rel s)
      (comparison_postcompose (s .A) (s .B) (s .e) (s .Af) (s .Bf) (s .Bf)
         w (comparison_refl (s .B) (s .Bf))) w
  ≔ comparison_bridge_from_obs_eq s
      (comparison_postcompose (s .A) (s .B) (s .e) (s .Af) (s .Bf) (s .Bf)
         w (comparison_refl (s .B) (s .Bf))) w (post_unit_obs s w)

def pre_unit_bridge (s : ComparisonState) (w : Comparison s)
  : Br Comparison (rel s)
      (comparison_precompose (s .A) (s .B) (s .e) (s .Af) (s .Af) (s .Bf)
         (comparison_refl (s .A) (s .Af)) w) w
  ≔ comparison_bridge_from_obs_eq s
      (comparison_precompose (s .A) (s .B) (s .e) (s .Af) (s .Af) (s .Bf)
         (comparison_refl (s .A) (s .Af)) w) w (pre_unit_obs s w)

{` Full relative comparison examples, with the actual original
endpoints restored after composing with the identity code. `}
def post_unit_relative (s0 s1 : ComparisonState)
  (s2 : Br ComparisonState s0 s1) (w0 : Comparison s0) (w1 : Comparison s1)
  (w2 : Br Comparison s2 w0 w1)
  : Br Comparison s2 w0 w1
  ≔ replace_comparison_endpoints s0 s1 s2
      (comparison_postcompose (s0 .A) (s0 .B) (s0 .e) (s0 .Af) (s0 .Bf)
         (s0 .Bf) w0 (comparison_refl (s0 .B) (s0 .Bf)))
      (comparison_postcompose (s1 .A) (s1 .B) (s1 .e) (s1 .Af) (s1 .Bf)
         (s1 .Bf) w1 (comparison_refl (s1 .B) (s1 .Bf))) w0 w1
      (post_unit_obs s0 w0) (post_unit_obs s1 w1)
      (rel comparison_postcompose (s2 .A) (s2 .B) (s2 .e) (s2 .Af) (s2 .Bf)
         (s2 .Bf) w2 (rel comparison_refl (s2 .B) (s2 .Bf)))

{` Both full-fibre patch operations keep the chosen first witness,
including the arbitrary prescribed relative bridge. `}
def forward_replacement_projection (s : ForwardReplacementState)
  (z : ForwardReplacementFamily .fibre s)
  : eq (Br isFibrant (s .r .s2 .B) (s .r .z0 .fst) (s .r .z1 .fst))
      (forward_replacement_new .fibre s z .fst) (z .fst)
  ≔ rfl.

def backward_replacement_projection (s : BackwardReplacementState)
  (z : BackwardReplacementFamily .fibre s)
  : eq (Br isFibrant (s .r .s2 .A) (s .r .z0 .fst) (s .r .z1 .fst))
      (backward_replacement_new .fibre s z .fst) (z .fst)
  ≔ rfl.
