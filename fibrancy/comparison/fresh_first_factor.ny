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

def backward_a_child_map
  : FamMap (DecoratedFamily BackwardComplete BackwardAParam) FibrancyFamily
  ≔ (
  base ≔ s ↦ s .fst .mid .A (s .snd .fst) (s .snd .snd),
  fibre ≔ s z ↦ z .snd .snd .fst .id (s .snd .fst) (s .snd .snd))

{` The backward child first component depends only on the A-input, even
before any choice of B-input or inverse-image paths. `}
def backward_child_factor
  : eq
      (FamMap (DecoratedFamily BackwardComplete BackwardFreshInput)
         FibrancyFamily)
      (map_compose (DecoratedFamily BackwardComplete BackwardFreshInput)
         BackwardFamily FibrancyFamily backward_child_map backward_first)
      (map_compose (DecoratedFamily BackwardComplete BackwardFreshInput)
         (DecoratedFamily BackwardComplete BackwardAParam) FibrancyFamily
         (dec_change zero. BackwardComplete BackwardFreshInput
            BackwardAParam backward_param_a) backward_a_child_map)
  ≔ rfl.

def backward_child_factor_n (n : Dim)
  : eq
      (FamMap (DecAt n BackwardComplete BackwardFreshInput)
         (boundary_n n FibrancyFamily))
      (map_compose (DecAt n BackwardComplete BackwardFreshInput)
         (boundary_n n BackwardFamily) (boundary_n n FibrancyFamily)
         (dec_apply_n n BackwardComplete BackwardFamily BackwardFreshInput
            backward_child_map)
         (map_n n BackwardFamily FibrancyFamily backward_first))
      (map_compose (DecAt n BackwardComplete BackwardFreshInput)
         (DecAt n BackwardComplete BackwardAParam)
         (boundary_n n FibrancyFamily)
         (dec_change n BackwardComplete BackwardFreshInput BackwardAParam
            backward_param_a)
         (dec_apply_n n BackwardComplete FibrancyFamily BackwardAParam
            backward_a_child_map))
  ≔ dec_factor_n n BackwardComplete BackwardFamily FibrancyFamily
      BackwardFreshInput BackwardAParam backward_child_map backward_first
      backward_param_a backward_a_child_map backward_child_factor

def backward_first_state (n : Dim)
  (s : (boundary_n n BackwardFamily) .base)
  : (boundary_n n FibrancyFamily) .base
  ≔ (map_n n BackwardFamily FibrancyFamily backward_first) .base s

def backward_first_value (n : Dim)
  (s : (boundary_n n BackwardFamily) .base)
  (z : (boundary_n n BackwardFamily) .fibre s)
  : (boundary_n n FibrancyFamily) .fibre (backward_first_state n s)
  ≔ (map_n n BackwardFamily FibrancyFamily backward_first) .fibre s z

def backward_fixed_first (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  : (boundary_n n FibrancyFamily) .base
  ≔ dec_eval n BackwardComplete FibrancyFamily BackwardAParam
      backward_a_child_map (BackwardFreshBase n x) a

def backward_direct_child (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  (u : BackwardFreshPick n x a)
  : (boundary_n n BackwardFamily) .base
  ≔ dec_eval n BackwardComplete BackwardFamily BackwardFreshInput
      backward_child_map (BackwardFreshBase n x)
      (backward_fresh_choice n x a u)

{` At variable depth the factorisation is an outer equality of full
projected boundary states. It is not asserted to be judgmental. `}
def backward_fixed_first_path (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  (u : BackwardFreshPick n x a)
  : eq ((boundary_n n FibrancyFamily) .base)
      (backward_first_state n (backward_direct_child n x a u))
      (backward_fixed_first n x a)
  ≔
  let L ≔ DecAt n BackwardComplete BackwardFreshInput in
  let M ≔ DecAt n BackwardComplete BackwardAParam in
  let H ≔ boundary_n n BackwardFamily in
  let K ≔ boundary_n n FibrancyFamily in
  let v ≔ backward_fresh_choice n x a u in
  let b
    ≔ param_map_n n BackwardComplete BackwardFreshInput BackwardAParam
        backward_param_a (BackwardFreshBase n x) v in
  let g
    ≔ dec_apply_n n BackwardComplete FibrancyFamily BackwardAParam
        backward_a_child_map in
  let p
    ≔ outer.ap (FamMap L K) (K .base)
        (m ↦ m .base (BackwardFreshBase n x, v))
        (map_compose L H K
           (dec_apply_n n BackwardComplete BackwardFamily
              BackwardFreshInput backward_child_map)
           (map_n n BackwardFamily FibrancyFamily backward_first))
        (map_compose L M K
           (dec_change n BackwardComplete BackwardFreshInput BackwardAParam
              backward_param_a) g) (backward_child_factor_n n) in
  let q
    ≔ outer.ap (BackwardFreshA n x) (K .base)
        (c ↦ backward_fixed_first n x c) b a
        (backward_fresh_choice_a n x a u) in
  eq.cat (K .base) (backward_first_state n (backward_direct_child n x a u))
    (backward_fixed_first n x b) (backward_fixed_first n x a) p q

{` Transport only the projected first-component observation into the
fixed-A codomain. This makes the required-versus-selected path
available without assuming a full same-depth recursive filler. `}
def BackwardFixedValue (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  : Type
  ≔ (boundary_n n FibrancyFamily) .fibre (backward_fixed_first n x a)

def backward_align_first (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  (u : BackwardFreshPick n x a)
  (v : (boundary_n n FibrancyFamily) .fibre
         (backward_first_state n (backward_direct_child n x a u)))
  : BackwardFixedValue n x a
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  outer.tr (K .base) (K .fibre)
    (backward_first_state n (backward_direct_child n x a u))
    (backward_fixed_first n x a) (backward_fixed_first_path n x a u) v

def backward_aligned_first_path (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  (f : (s : (boundary_n n BackwardFamily) .base)
       → (boundary_n n FibrancyFamily) .fibre (backward_first_state n s))
  : let a ≔ backward_fresh_inverse n x b in
    eq (BackwardFixedValue n x a)
      (backward_align_first n x a (backward_fresh_required n x b)
         (f (backward_direct_child n x a (backward_fresh_required n x b))))
      (backward_align_first n x a (backward_fresh_selected n x a)
         (f (backward_direct_child n x a (backward_fresh_selected n x a))))
  ≔
  let a ≔ backward_fresh_inverse n x b in
  let H : BackwardFreshPick n x a → BackwardFixedValue n x a
    ≔ u ↦ backward_align_first n x a u (f (backward_direct_child n x a u))
    in
  outer.ap (BackwardFreshPick n x a) (BackwardFixedValue n x a) H
    (backward_fresh_required n x b) (backward_fresh_selected n x a)
    (backward_fresh_pick_path n x b)

{` Turn the common-codomain path into a path in the required state's
first fibre. The comparison recursion may consume this request as
state; no comparison witness is transported by this construction. `}
def tr_inverse_round (S : Type) (P : S → Type) (s t : S) (p : eq S s t)
  (v : P s)
  : eq (P s) (outer.tr S P t s (eq.inv S s t p) (outer.tr S P s t p v)) v
  ≔ match p [ rfl. ↦ rfl. ]

def backward_required_child (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  : (boundary_n n BackwardFamily) .base
  ≔ backward_direct_child n x (backward_fresh_inverse n x b)
      (backward_fresh_required n x b)

def BackwardFirstAt (n : Dim) (s : (boundary_n n BackwardFamily) .base)
  : Type
  ≔ (boundary_n n FibrancyFamily) .fibre (backward_first_state n s)

def BackwardFirstFill (n : Dim) : Type
  ≔ (s : (boundary_n n BackwardFamily) .base) → BackwardFirstAt n s

def backward_unalign_first (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  (u : BackwardFreshPick n x a) (v : BackwardFixedValue n x a)
  : BackwardFirstAt n (backward_direct_child n x a u)
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  let s ≔ backward_first_state n (backward_direct_child n x a u) in
  let t ≔ backward_fixed_first n x a in
  outer.tr (K .base) (K .fibre) t s
    (eq.inv (K .base) s t (backward_fixed_first_path n x a u)) v

def backward_unalign_round (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (a : BackwardFreshA n x)
  (u : BackwardFreshPick n x a)
  (v : BackwardFirstAt n (backward_direct_child n x a u))
  : eq (BackwardFirstAt n (backward_direct_child n x a u))
      (backward_unalign_first n x a u (backward_align_first n x a u v)) v
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  tr_inverse_round (K .base) (K .fibre)
    (backward_first_state n (backward_direct_child n x a u))
    (backward_fixed_first n x a) (backward_fixed_first_path n x a u) v

def backward_required_first (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  (f : BackwardFirstFill n)
  : BackwardFirstAt n (backward_required_child n x b)
  ≔
  let a ≔ backward_fresh_inverse n x b in
  let w ≔ backward_fresh_selected n x a in
  backward_unalign_first n x a (backward_fresh_required n x b)
    (backward_align_first n x a w (f (backward_direct_child n x a w)))

def backward_required_first_path (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  (f : BackwardFirstFill n)
  : eq (BackwardFirstAt n (backward_required_child n x b))
      (f (backward_required_child n x b)) (backward_required_first n x b f)
  ≔
  let a ≔ backward_fresh_inverse n x b in
  let u ≔ backward_fresh_required n x b in
  let w ≔ backward_fresh_selected n x a in
  let D ≔ BackwardFirstAt n (backward_required_child n x b) in
  let v ≔ f (backward_required_child n x b) in
  let g ≔ backward_unalign_first n x a u in
  let t ≔ backward_align_first n x a u v in
  let t'
    ≔ backward_align_first n x a w (f (backward_direct_child n x a w)) in
  eq.cat D v (g t) (g t')
    (eq.inv D (g t) v (backward_unalign_round n x a u v))
    (outer.ap (BackwardFixedValue n x a) D g t t'
       (backward_aligned_first_path n x b f))

def BackwardPrescribedFirst (n : Dim) (f : BackwardFirstFill n) : Type
  ≔ sig (
  state : (boundary_n n BackwardFamily) .base,
  first : BackwardFirstAt n state,
  path : eq (BackwardFirstAt n state) (f state) first )

def backward_fresh_prescribed_first (n : Dim) (f : BackwardFirstFill n)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  : BackwardPrescribedFirst n f
  ≔ (
  state ≔ backward_required_child n x b,
  first ≔ backward_required_first n x b f,
  path ≔ backward_required_first_path n x b f)
