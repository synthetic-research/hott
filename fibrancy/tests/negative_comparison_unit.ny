import "../foundations/outer_fragment"
import "../foundations/bridge_iso"
import "../foundations/transfer"
import "../comparison/reverse_obs"
import "../comparison/identity_comparison"
import "../comparison/comparison_rebase"

{` Local path unit laws do not give judgmental eta of the whole code. `}
def bad_comparison_unit (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibIso A B e Af Bf)
  : eq (FibIso A B e Af Bf) (fib_postcompose A B e Af Bf Bf w (fib_id_compare B Bf)) w ≔ rfl.
