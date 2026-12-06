import "../foundations/outer_fragment"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/backward_specs"
import "../comparison/identity_comparison"
import "../comparison/comparison_composition"

{` Local path unit laws do not give judgmental eta of the whole code. `}
def bad_comparison_unit (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibIso A B e Af Bf)
  : eq (FibIso A B e Af Bf) (fib_postcompose A B e Af Bf Bf w (fib_id_compare B Bf)) w ≔ rfl.
