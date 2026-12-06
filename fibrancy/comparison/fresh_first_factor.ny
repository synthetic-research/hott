import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/parameter_selection"
import "../boundary/parameter_factor"
import "comparison_tower"
import "backward"
import "../examples/backward_direction_fill"
import "../examples/backward_cross_child"
import "fresh_child_uniform"
import "fresh_backward_alignment"

def FibrancyFamily : Family ≔ (base ≔ Type, fibre ≔ isFibrant)

def backward_first : FamMap BackwardFamily FibrancyFamily ≔ (
  base ≔ s ↦ s .A,
  fibre ≔ s z ↦ z .fst)

def back_a_child_map
  : FamMap (DecoratedFamily BackComplete BackAParam) FibrancyFamily
  ≔ (
  base ≔ s ↦ s .fst .mid .A (s .snd .fst) (s .snd .snd),
  fibre ≔ s z ↦ z .snd .snd .fst .id (s .snd .fst) (s .snd .snd))

{` The reverse child first component depends only on the A-input, even
before any choice of B-input or inverse-image paths. `}
def back_child_factor
  : eq
      (FamMap (DecoratedFamily BackComplete BackwardFreshInput)
         FibrancyFamily)
      (map_compose (DecoratedFamily BackComplete BackwardFreshInput)
         BackwardFamily FibrancyFamily backward_child_map backward_first)
      (map_compose (DecoratedFamily BackComplete BackwardFreshInput)
         (DecoratedFamily BackComplete BackAParam) FibrancyFamily
         (dec_change zero. BackComplete BackwardFreshInput BackAParam
            back_param_a) back_a_child_map)
  ≔ rfl.

def back_child_factor_n (n : Dim)
  : eq
      (FamMap (DecAt n BackComplete BackwardFreshInput)
         (boundary_n n FibrancyFamily))
      (map_compose (DecAt n BackComplete BackwardFreshInput)
         (boundary_n n BackwardFamily) (boundary_n n FibrancyFamily)
         (dec_apply_n n BackComplete BackwardFamily BackwardFreshInput
            backward_child_map)
         (map_n n BackwardFamily FibrancyFamily backward_first))
      (map_compose (DecAt n BackComplete BackwardFreshInput)
         (DecAt n BackComplete BackAParam) (boundary_n n FibrancyFamily)
         (dec_change n BackComplete BackwardFreshInput BackAParam
            back_param_a)
         (dec_apply_n n BackComplete FibrancyFamily BackAParam
            back_a_child_map))
  ≔ dec_factor_n n BackComplete BackwardFamily FibrancyFamily
      BackwardFreshInput BackAParam backward_child_map backward_first
      back_param_a back_a_child_map back_child_factor

def back_first_state (n : Dim) (s : (boundary_n n BackwardFamily) .base)
  : (boundary_n n FibrancyFamily) .base
  ≔ (map_n n BackwardFamily FibrancyFamily backward_first) .base s

def back_first_value (n : Dim) (s : (boundary_n n BackwardFamily) .base)
  (z : (boundary_n n BackwardFamily) .fibre s)
  : (boundary_n n FibrancyFamily) .fibre (back_first_state n s)
  ≔ (map_n n BackwardFamily FibrancyFamily backward_first) .fibre s z

def back_fixed_first (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  : (boundary_n n FibrancyFamily) .base
  ≔ dec_eval n BackComplete FibrancyFamily BackAParam back_a_child_map
      (BackFreshBase n x) a

def back_direct_child (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  (u : BackFreshPick n x a)
  : (boundary_n n BackwardFamily) .base
  ≔ dec_eval n BackComplete BackwardFamily BackwardFreshInput
      backward_child_map (BackFreshBase n x) (back_fresh_choice n x a u)

{` At variable depth the factorisation is an outer equality of full
projected boundary states. It is not asserted to be judgmental. `}
def back_fixed_first_path (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  (u : BackFreshPick n x a)
  : eq ((boundary_n n FibrancyFamily) .base)
      (back_first_state n (back_direct_child n x a u))
      (back_fixed_first n x a)
  ≔
  let L ≔ DecAt n BackComplete BackwardFreshInput in
  let M ≔ DecAt n BackComplete BackAParam in
  let H ≔ boundary_n n BackwardFamily in
  let K ≔ boundary_n n FibrancyFamily in
  let v ≔ back_fresh_choice n x a u in
  let b
    ≔ param_map_n n BackComplete BackwardFreshInput BackAParam back_param_a
        (BackFreshBase n x) v in
  let g
    ≔ dec_apply_n n BackComplete FibrancyFamily BackAParam back_a_child_map
    in
  let p
    ≔ outer.ap (FamMap L K) (K .base) (m ↦ m .base (BackFreshBase n x, v))
        (map_compose L H K
           (dec_apply_n n BackComplete BackwardFamily BackwardFreshInput
              backward_child_map)
           (map_n n BackwardFamily FibrancyFamily backward_first))
        (map_compose L M K
           (dec_change n BackComplete BackwardFreshInput BackAParam
              back_param_a) g) (back_child_factor_n n) in
  let q
    ≔ outer.ap (BackFreshA n x) (K .base) (c ↦ back_fixed_first n x c) b a
        (back_fresh_choice_a n x a u) in
  eq.cat (K .base) (back_first_state n (back_direct_child n x a u))
    (back_fixed_first n x b) (back_fixed_first n x a) p q

{` Transport only the projected first-component observation into the
fixed-A codomain. This makes the required-versus-selected path
available without assuming a full same-depth recursive filler. `}
def BackFixedValue (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  : Type
  ≔ (boundary_n n FibrancyFamily) .fibre (back_fixed_first n x a)

def back_align_first (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  (u : BackFreshPick n x a)
  (v : (boundary_n n FibrancyFamily) .fibre
         (back_first_state n (back_direct_child n x a u)))
  : BackFixedValue n x a
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  outer.tr (K .base) (K .fibre)
    (back_first_state n (back_direct_child n x a u))
    (back_fixed_first n x a) (back_fixed_first_path n x a u) v

def back_aligned_first_path (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackFreshB n x)
  (f : (s : (boundary_n n BackwardFamily) .base)
       → (boundary_n n FibrancyFamily) .fibre (back_first_state n s))
  : let a ≔ back_fresh_inverse n x b in
    eq (BackFixedValue n x a)
      (back_align_first n x a (back_fresh_required n x b)
         (f (back_direct_child n x a (back_fresh_required n x b))))
      (back_align_first n x a (back_fresh_selected n x a)
         (f (back_direct_child n x a (back_fresh_selected n x a))))
  ≔
  let a ≔ back_fresh_inverse n x b in
  let H : BackFreshPick n x a → BackFixedValue n x a
    ≔ u ↦ back_align_first n x a u (f (back_direct_child n x a u)) in
  outer.ap (BackFreshPick n x a) (BackFixedValue n x a) H
    (back_fresh_required n x b) (back_fresh_selected n x a)
    (back_fresh_pick_path n x b)

{` Turn the common-codomain path into a path in the required state's
first fibre. The comparison recursion may consume this request as
state; no comparison witness is transported by this construction. `}
def tr_inverse_round (S : Type) (P : S → Type) (s t : S) (p : eq S s t)
  (v : P s)
  : eq (P s) (outer.tr S P t s (eq.inv S s t p) (outer.tr S P s t p v)) v
  ≔ match p [ rfl. ↦ rfl. ]

def back_required_child (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackFreshB n x)
  : (boundary_n n BackwardFamily) .base
  ≔ back_direct_child n x (back_fresh_inverse n x b)
      (back_fresh_required n x b)

def BackFirstAt (n : Dim) (s : (boundary_n n BackwardFamily) .base) : Type
  ≔ (boundary_n n FibrancyFamily) .fibre (back_first_state n s)

def BackFirstFill (n : Dim) : Type
  ≔ (s : (boundary_n n BackwardFamily) .base) → BackFirstAt n s

def back_unalign_first (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  (u : BackFreshPick n x a) (v : BackFixedValue n x a)
  : BackFirstAt n (back_direct_child n x a u)
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  let s ≔ back_first_state n (back_direct_child n x a u) in
  let t ≔ back_fixed_first n x a in
  outer.tr (K .base) (K .fibre) t s
    (eq.inv (K .base) s t (back_fixed_first_path n x a u)) v

def back_unalign_round (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackFreshA n x)
  (u : BackFreshPick n x a) (v : BackFirstAt n (back_direct_child n x a u))
  : eq (BackFirstAt n (back_direct_child n x a u))
      (back_unalign_first n x a u (back_align_first n x a u v)) v
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  tr_inverse_round (K .base) (K .fibre)
    (back_first_state n (back_direct_child n x a u))
    (back_fixed_first n x a) (back_fixed_first_path n x a u) v

def back_required_first (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackFreshB n x)
  (f : BackFirstFill n)
  : BackFirstAt n (back_required_child n x b)
  ≔
  let a ≔ back_fresh_inverse n x b in
  let w ≔ back_fresh_selected n x a in
  back_unalign_first n x a (back_fresh_required n x b)
    (back_align_first n x a w (f (back_direct_child n x a w)))

def back_required_first_path (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackFreshB n x)
  (f : BackFirstFill n)
  : eq (BackFirstAt n (back_required_child n x b))
      (f (back_required_child n x b)) (back_required_first n x b f)
  ≔
  let a ≔ back_fresh_inverse n x b in
  let u ≔ back_fresh_required n x b in
  let w ≔ back_fresh_selected n x a in
  let D ≔ BackFirstAt n (back_required_child n x b) in
  let v ≔ f (back_required_child n x b) in
  let g ≔ back_unalign_first n x a u in
  let t ≔ back_align_first n x a u v in
  let t' ≔ back_align_first n x a w (f (back_direct_child n x a w)) in
  eq.cat D v (g t) (g t') (eq.inv D (g t) v (back_unalign_round n x a u v))
    (outer.ap (BackFixedValue n x a) D g t t'
       (back_aligned_first_path n x b f))

def BackFirstRequest (n : Dim) (f : BackFirstFill n) : Type ≔ sig (
  state : (boundary_n n BackwardFamily) .base,
  first : BackFirstAt n state,
  path : eq (BackFirstAt n state) (f state) first )

def back_fresh_request (n : Dim) (f : BackFirstFill n)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackFreshB n x)
  : BackFirstRequest n f
  ≔ (
  state ≔ back_required_child n x b,
  first ≔ back_required_first n x b f,
  path ≔ back_required_first_path n x b f)
