import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/backward_specs"
import "../comparison/identity_comparison"
import "../comparison/comparison_composition"

{` Local path unit laws do not give judgmental eta of the whole code. `}
def bad_comparison_unit (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf)
  : eq (FibrancyComparison A B e Af Bf) (comparison_postcompose A B e Af Bf Bf w (comparison_refl B Bf)) w ≔ rfl.
