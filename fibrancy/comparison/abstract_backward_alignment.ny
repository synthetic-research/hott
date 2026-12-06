import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/dependent_equality"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../boundary/parameter_selection"
import "../boundary/parameter_factor"
import "../boundary/dependent_boundary"
import "../boundary/direct_fresh_parameters"
import "backward_specs"
import "fresh_first_factor"
import "abstract_backward_family"
import "abstract_backward_grid"

def abstract_backward_dep_split
  : DepSplit AbstractBackwardFamily FibrancyFamily
  ≔ (
  base ≔ s ↦ s .A,
  code ≔ s a ↦
    FibrancyComparisonWithBridgeEquiv (s .N) (s .A) (s .B) (s .e) a (s .Bf),
  equiv ≔ s ↦ id_eqv (AbstractBackwardFibre s))

def abstract_backward_first_map
  : FamMap AbstractBackwardFamily FibrancyFamily
  ≔ split_first_map AbstractBackwardFamily FibrancyFamily
      abstract_backward_dep_split

def abstract_backward_param_a (s : AbstractBackwardComplete .base)
  (d : AbstractBackwardChoice s)
  : AbstractBackwardA s
  ≔ d .fst

def abstract_backward_param_a_law (s : AbstractBackwardComplete .base)
  (a : AbstractBackwardA s) (u : AbstractBackwardPick s a)
  : eq (AbstractBackwardA s)
      (abstract_backward_param_a s (abstract_backward_choice s a u)) a
  ≔ rfl.

def abstract_backward_grid_choice_a (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x) (u : AbstractBackwardGridPick n x a)
  : eq (AbstractBackwardGridA n x)
      (param_map_n n AbstractBackwardComplete AbstractBackwardChoice
         AbstractBackwardA abstract_backward_param_a
         (AbstractBackwardGridBase n x)
         (abstract_backward_grid_choice n x a u)) a
  ≔ param_lift_projection n AbstractBackwardComplete AbstractBackwardA
      AbstractBackwardChoice AbstractBackwardPick abstract_backward_choice
      abstract_backward_param_a abstract_backward_param_a_law
      (AbstractBackwardGridBase n x) a u

def abstract_backward_a_child_map
  : FamMap (DecoratedFamily AbstractBackwardComplete AbstractBackwardA)
      FibrancyFamily
  ≔ (
  base ≔ s ↦ s .fst .mid .A (s .snd .fst) (s .snd .snd),
  fibre ≔ s z ↦ z .snd .snd .fst .id (s .snd .fst) (s .snd .snd))

{` The backward child first component depends only on the A-input, even
before any choice of B-input or inverse-image paths. `}
def abstract_backward_child_factor
  : eq
      (FamMap
         (DecoratedFamily AbstractBackwardComplete AbstractBackwardChoice)
         FibrancyFamily)
      (map_compose
         (DecoratedFamily AbstractBackwardComplete AbstractBackwardChoice)
         AbstractBackwardFamily FibrancyFamily abstract_backward_child_map
         abstract_backward_first_map)
      (map_compose
         (DecoratedFamily AbstractBackwardComplete AbstractBackwardChoice)
         (DecoratedFamily AbstractBackwardComplete AbstractBackwardA)
         FibrancyFamily
         (dec_change zero. AbstractBackwardComplete AbstractBackwardChoice
            AbstractBackwardA abstract_backward_param_a)
         abstract_backward_a_child_map)
  ≔ rfl.

def abstract_backward_child_factor_n (n : Dim)
  : eq
      (FamMap (DecAt n AbstractBackwardComplete AbstractBackwardChoice)
         (boundary_n n FibrancyFamily))
      (map_compose
         (DecAt n AbstractBackwardComplete AbstractBackwardChoice)
         (boundary_n n AbstractBackwardFamily)
         (boundary_n n FibrancyFamily)
         (dec_apply_n n AbstractBackwardComplete AbstractBackwardFamily
            AbstractBackwardChoice abstract_backward_child_map)
         (map_n n AbstractBackwardFamily FibrancyFamily
            abstract_backward_first_map))
      (map_compose
         (DecAt n AbstractBackwardComplete AbstractBackwardChoice)
         (DecAt n AbstractBackwardComplete AbstractBackwardA)
         (boundary_n n FibrancyFamily)
         (dec_change n AbstractBackwardComplete AbstractBackwardChoice
            AbstractBackwardA abstract_backward_param_a)
         (dec_apply_n n AbstractBackwardComplete FibrancyFamily
            AbstractBackwardA abstract_backward_a_child_map))
  ≔ dec_factor_n n AbstractBackwardComplete AbstractBackwardFamily
      FibrancyFamily AbstractBackwardChoice AbstractBackwardA
      abstract_backward_child_map abstract_backward_first_map
      abstract_backward_param_a abstract_backward_a_child_map
      abstract_backward_child_factor

def abstract_backward_first_state (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  : (boundary_n n FibrancyFamily) .base
  ≔ (map_n n AbstractBackwardFamily FibrancyFamily
       abstract_backward_first_map) .base s

def abstract_backward_first_value (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  (z : (boundary_n n AbstractBackwardFamily) .fibre s)
  : (boundary_n n FibrancyFamily) .fibre
      (abstract_backward_first_state n s)
  ≔ (map_n n AbstractBackwardFamily FibrancyFamily
       abstract_backward_first_map) .fibre s z

def abstract_backward_fixed_first (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x)
  : (boundary_n n FibrancyFamily) .base
  ≔ dec_eval n AbstractBackwardComplete FibrancyFamily AbstractBackwardA
      abstract_backward_a_child_map (AbstractBackwardGridBase n x) a

{` At variable depth the factorisation is an outer equality of full
projected boundary states. It is not asserted to be judgmental. `}
def abstract_backward_fixed_first_path (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x) (u : AbstractBackwardGridPick n x a)
  : eq ((boundary_n n FibrancyFamily) .base)
      (abstract_backward_first_state n
         (abstract_backward_grid_child n x a u))
      (abstract_backward_fixed_first n x a)
  ≔
  let L ≔ DecAt n AbstractBackwardComplete AbstractBackwardChoice in
  let M ≔ DecAt n AbstractBackwardComplete AbstractBackwardA in
  let H ≔ boundary_n n AbstractBackwardFamily in
  let K ≔ boundary_n n FibrancyFamily in
  let v ≔ abstract_backward_grid_choice n x a u in
  let b
    ≔ param_map_n n AbstractBackwardComplete AbstractBackwardChoice
        AbstractBackwardA abstract_backward_param_a
        (AbstractBackwardGridBase n x) v in
  let g
    ≔ dec_apply_n n AbstractBackwardComplete FibrancyFamily
        AbstractBackwardA abstract_backward_a_child_map in
  let p
    ≔ outer.ap (FamMap L K) (K .base)
        (m ↦ m .base (AbstractBackwardGridBase n x, v))
        (map_compose L H K
           (dec_apply_n n AbstractBackwardComplete AbstractBackwardFamily
              AbstractBackwardChoice abstract_backward_child_map)
           (map_n n AbstractBackwardFamily FibrancyFamily
              abstract_backward_first_map))
        (map_compose L M K
           (dec_change n AbstractBackwardComplete AbstractBackwardChoice
              AbstractBackwardA abstract_backward_param_a) g)
        (abstract_backward_child_factor_n n) in
  let q
    ≔ outer.ap (AbstractBackwardGridA n x) (K .base)
        (c ↦ abstract_backward_fixed_first n x c) b a
        (abstract_backward_grid_choice_a n x a u) in
  eq.cat (K .base)
    (abstract_backward_first_state n (abstract_backward_grid_child n x a u))
    (abstract_backward_fixed_first n x b)
    (abstract_backward_fixed_first n x a) p q

{` Transport only the projected first-component observation into the
fixed-A codomain. This makes the required-versus-selected path
available without assuming a full same-depth recursive filler. `}
def AbstractBackwardFixedValue (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x)
  : Type
  ≔ (boundary_n n FibrancyFamily) .fibre
      (abstract_backward_fixed_first n x a)

def abstract_backward_align_first (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x) (u : AbstractBackwardGridPick n x a)
  (v : (boundary_n n FibrancyFamily) .fibre
         (abstract_backward_first_state n
            (abstract_backward_grid_child n x a u)))
  : AbstractBackwardFixedValue n x a
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  outer.tr (K .base) (K .fibre)
    (abstract_backward_first_state n (abstract_backward_grid_child n x a u))
    (abstract_backward_fixed_first n x a)
    (abstract_backward_fixed_first_path n x a u) v

def abstract_backward_aligned_first_path (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  (f : (s : (boundary_n n AbstractBackwardFamily) .base)
       → (boundary_n n FibrancyFamily) .fibre
           (abstract_backward_first_state n s))
  : let a ≔ abstract_backward_grid_inverse n x b in
    eq (AbstractBackwardFixedValue n x a)
      (abstract_backward_align_first n x a
         (abstract_backward_grid_required n x b)
         (f
            (abstract_backward_grid_child n x a
               (abstract_backward_grid_required n x b))))
      (abstract_backward_align_first n x a
         (abstract_backward_grid_selected n x a)
         (f
            (abstract_backward_grid_child n x a
               (abstract_backward_grid_selected n x a))))
  ≔
  let a ≔ abstract_backward_grid_inverse n x b in
  let H : AbstractBackwardGridPick n x a → AbstractBackwardFixedValue n x a
    ≔ u ↦
      abstract_backward_align_first n x a u
        (f (abstract_backward_grid_child n x a u)) in
  outer.ap (AbstractBackwardGridPick n x a)
    (AbstractBackwardFixedValue n x a) H
    (abstract_backward_grid_required n x b)
    (abstract_backward_grid_selected n x a)
    (abstract_backward_grid_path n x b)

{` Turn the common-codomain path into a path in the required state's
first fibre. The comparison recursion may consume this prescribed first
component as state; no comparison witness is transported by this
construction. `}
def abstract_backward_required_child (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : (boundary_n n AbstractBackwardFamily) .base
  ≔ abstract_backward_grid_child n x (abstract_backward_grid_inverse n x b)
      (abstract_backward_grid_required n x b)

def AbstractBackwardFirstAt (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  : Type
  ≔ (boundary_n n FibrancyFamily) .fibre
      (abstract_backward_first_state n s)

def AbstractBackwardFirstFill (n : Dim) : Type
  ≔ (s : (boundary_n n AbstractBackwardFamily) .base)
    → AbstractBackwardFirstAt n s

def abstract_backward_unalign_first (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x) (u : AbstractBackwardGridPick n x a)
  (v : AbstractBackwardFixedValue n x a)
  : AbstractBackwardFirstAt n (abstract_backward_grid_child n x a u)
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  let s
    ≔ abstract_backward_first_state n
        (abstract_backward_grid_child n x a u) in
  let t ≔ abstract_backward_fixed_first n x a in
  outer.tr (K .base) (K .fibre) t s
    (eq.inv (K .base) s t (abstract_backward_fixed_first_path n x a u)) v

def abstract_backward_unalign_round (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackwardGridA n x) (u : AbstractBackwardGridPick n x a)
  (v : AbstractBackwardFirstAt n (abstract_backward_grid_child n x a u))
  : eq (AbstractBackwardFirstAt n (abstract_backward_grid_child n x a u))
      (abstract_backward_unalign_first n x a u
         (abstract_backward_align_first n x a u v)) v
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  tr_inverse_round (K .base) (K .fibre)
    (abstract_backward_first_state n (abstract_backward_grid_child n x a u))
    (abstract_backward_fixed_first n x a)
    (abstract_backward_fixed_first_path n x a u) v

def abstract_backward_required_first (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x) (f : AbstractBackwardFirstFill n)
  : AbstractBackwardFirstAt n (abstract_backward_required_child n x b)
  ≔
  let a ≔ abstract_backward_grid_inverse n x b in
  let w ≔ abstract_backward_grid_selected n x a in
  abstract_backward_unalign_first n x a
    (abstract_backward_grid_required n x b)
    (abstract_backward_align_first n x a w
       (f (abstract_backward_grid_child n x a w)))

def abstract_backward_required_first_path (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x) (f : AbstractBackwardFirstFill n)
  : eq (AbstractBackwardFirstAt n (abstract_backward_required_child n x b))
      (f (abstract_backward_required_child n x b))
      (abstract_backward_required_first n x b f)
  ≔
  let a ≔ abstract_backward_grid_inverse n x b in
  let u ≔ abstract_backward_grid_required n x b in
  let w ≔ abstract_backward_grid_selected n x a in
  let D
    ≔ AbstractBackwardFirstAt n (abstract_backward_required_child n x b) in
  let v ≔ f (abstract_backward_required_child n x b) in
  let g ≔ abstract_backward_unalign_first n x a u in
  let t ≔ abstract_backward_align_first n x a u v in
  let t'
    ≔ abstract_backward_align_first n x a w
        (f (abstract_backward_grid_child n x a w)) in
  eq.cat D v (g t) (g t')
    (eq.inv D (g t) v (abstract_backward_unalign_round n x a u v))
    (outer.ap (AbstractBackwardFixedValue n x a) D g t t'
       (abstract_backward_aligned_first_path n x b f))

def AbstractBackwardPrescribedFirst (n : Dim)
  (f : AbstractBackwardFirstFill n)
  : Type
  ≔ sig (
  state : (boundary_n n AbstractBackwardFamily) .base,
  first : AbstractBackwardFirstAt n state,
  path : eq (AbstractBackwardFirstAt n state) (f state) first )

def abstract_backward_fresh_prescribed_first (n : Dim)
  (f : AbstractBackwardFirstFill n)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : AbstractBackwardPrescribedFirst n f
  ≔ (
  state ≔ abstract_backward_required_child n x b,
  first ≔ abstract_backward_required_first n x b f,
  path ≔ abstract_backward_required_first_path n x b f)

def AbstractBackwardSplit (n : Dim)
  : OverSplit (boundary_n n AbstractBackwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n AbstractBackwardFamily FibrancyFamily
         abstract_backward_first_map)
  ≔ dep_over_n n AbstractBackwardFamily FibrancyFamily
      abstract_backward_dep_split

def AbstractBackwardCodeAt (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  (v : AbstractBackwardFirstAt n s)
  : Type
  ≔ AbstractBackwardSplit n .code s v

def abstract_backward_pack (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  (v : AbstractBackwardFirstAt n s) (c : AbstractBackwardCodeAt n s v)
  : (boundary_n n AbstractBackwardFamily) .fibre s
  ≔ AbstractBackwardSplit n .equiv s .fro (v, c)

def abstract_backward_pack_first (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  (v : AbstractBackwardFirstAt n s) (c : AbstractBackwardCodeAt n s v)
  : eq (AbstractBackwardFirstAt n s)
      (abstract_backward_first_value n s (abstract_backward_pack n s v c))
      v
  ≔ over_pack_first (boundary_n n AbstractBackwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n AbstractBackwardFamily FibrancyFamily
         abstract_backward_first_map) (AbstractBackwardSplit n) s v c

def abstract_backward_grid_required_law (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : eq (DirectFreshParam n AbstractBackwardFamily AbstractBackwardChoice x)
      (abstract_backward_grid_choice n x
         (abstract_backward_grid_inverse n x b)
         (abstract_backward_grid_required n x b))
      (param_map_n n AbstractBackwardComplete AbstractBackwardB
         AbstractBackwardChoice
         (s b ↦
          abstract_backward_choice s (abstract_backward_inverse s b)
            (abstract_backward_required s b))
         (AbstractBackwardGridBase n x) b)
  ≔ param_lift_over_map_law n AbstractBackwardComplete AbstractBackwardB
      AbstractBackwardA AbstractBackwardChoice AbstractBackwardPick
      abstract_backward_inverse abstract_backward_required
      abstract_backward_choice (AbstractBackwardGridBase n x) b

{` Evaluate the actual required B grid directly, including its two
reflexivity paths, rather than selecting a new inverse-choice grid. `}
def abstract_backward_actual_child (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : (boundary_n n AbstractBackwardFamily) .base
  ≔ direct_fresh_param_boundary n AbstractBackwardFamily
      AbstractBackwardFamily AbstractBackwardChoice
      abstract_backward_child_map x
      (param_map_n n AbstractBackwardComplete AbstractBackwardB
         AbstractBackwardChoice
         (s b ↦
          abstract_backward_choice s (abstract_backward_inverse s b)
            (abstract_backward_required s b))
         (AbstractBackwardGridBase n x) b)

def abstract_backward_actual_child_path (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : eq ((boundary_n n AbstractBackwardFamily) .base)
      (abstract_backward_required_child n x b)
      (abstract_backward_actual_child n x b)
  ≔
  let P ≔ DirectFreshParam n AbstractBackwardFamily
      AbstractBackwardChoice x in
  let S ≔ (boundary_n n AbstractBackwardFamily) .base in
  outer.ap P S
    (direct_fresh_param_boundary n AbstractBackwardFamily
       AbstractBackwardFamily AbstractBackwardChoice
       abstract_backward_child_map x)
    (abstract_backward_grid_choice n x
       (abstract_backward_grid_inverse n x b)
       (abstract_backward_grid_required n x b))
    (param_map_n n AbstractBackwardComplete AbstractBackwardB
       AbstractBackwardChoice
       (s b ↦ abstract_backward_choice s (abstract_backward_inverse s b)
         (abstract_backward_required s b))
       (AbstractBackwardGridBase n x) b)
    (abstract_backward_grid_required_law n x b)

{` A conditional code section for a given canonical first section.
The equality is eliminated before using the code section; this does
not construct the section, or establish a guarded recursive call. `}
def AbstractBackwardCodeFill (n : Dim) (f : AbstractBackwardFirstFill n)
  : Type
  ≔ (s : (boundary_n n AbstractBackwardFamily) .base)
    → AbstractBackwardCodeAt n s (f s)

def abstract_backward_code_at (n : Dim)
  (f : AbstractBackwardFirstFill n) (g : AbstractBackwardCodeFill n f)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  (v : AbstractBackwardFirstAt n s)
  (p : eq (AbstractBackwardFirstAt n s) (f s) v)
  : AbstractBackwardCodeAt n s v
  ≔ match p [ rfl. ↦ g s ]

def abstract_backward_fresh_aligned_code (n : Dim)
  (f : AbstractBackwardFirstFill n) (g : AbstractBackwardCodeFill n f)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : let r ≔ abstract_backward_fresh_prescribed_first n f x b in
    AbstractBackwardCodeAt n (r .state) (r .first)
  ≔
  let r ≔ abstract_backward_fresh_prescribed_first n f x b in
  abstract_backward_code_at n f g (r .state) (r .first) (r .path)

{` Reconstruction at the required state with the selected aligned
first component, not just a code over the selected inverse state. `}
def abstract_backward_fresh_aligned_fill (n : Dim)
  (f : AbstractBackwardFirstFill n) (g : AbstractBackwardCodeFill n f)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : (boundary_n n AbstractBackwardFamily) .fibre
      (abstract_backward_required_child n x b)
  ≔
  let r ≔ abstract_backward_fresh_prescribed_first n f x b in
  abstract_backward_pack n (r .state) (r .first)
    (abstract_backward_fresh_aligned_code n f g x b)

def abstract_backward_fresh_aligned_fill_first (n : Dim)
  (f : AbstractBackwardFirstFill n) (g : AbstractBackwardCodeFill n f)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackwardGridB n x)
  : let r ≔ abstract_backward_fresh_prescribed_first n f x b in
    eq (AbstractBackwardFirstAt n (r .state))
      (abstract_backward_first_value n (r .state)
         (abstract_backward_fresh_aligned_fill n f g x b))
      (r .first)
  ≔
  let r ≔ abstract_backward_fresh_prescribed_first n f x b in
  abstract_backward_pack_first n (r .state) (r .first)
    (abstract_backward_fresh_aligned_code n f g x b)
