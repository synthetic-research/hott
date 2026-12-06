import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/identity_comparison"
import "../comparison/backward_specs"

{` The observation-wise identification does not identify the whole
comparison judgmentally with the identity comparison. `}
def bad_self_cancellation (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf)
  : eq (FibrancyComparison B B (id_eqv B) Bf Bf)
      (comparison_common_source A B e Af Bf Bf w w) (comparison_refl B Bf)
  ≔ rfl.
