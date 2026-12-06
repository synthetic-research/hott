import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/identity_comparison"
import "../comparison/backward_specs"

{` The observational normalization does not identify the whole code
judgmentally with the identity comparison. `}
def bad_self_cancellation (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibIso A B e Af Bf)
  : eq (FibIso B B (id_eqv B) Bf Bf)
      (fib_common_source A B e Af Bf Bf w w) (fib_id_compare B Bf)
  ≔ rfl.
