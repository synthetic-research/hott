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
import "fresh_first_factor"
import "abstract_backward_family"
import "abstract_backward_grid"

def abstract_back_dep_split
  : DepSplit AbstractBackwardFamily FibrancyFamily
  ≔ (
  base ≔ s ↦ s .A,
  code ≔ s a ↦ FibIsoWithNext (s .N) (s .A) (s .B) (s .e) a (s .Bf),
  equiv ≔ s ↦ id_eqv (AbstractBackwardFibre s))

def abstract_back_first_map : FamMap AbstractBackwardFamily FibrancyFamily
  ≔ split_first_map AbstractBackwardFamily FibrancyFamily
      abstract_back_dep_split

def abstract_back_param_a (s : AbstractBackComplete .base)
  (d : AbstractBackChoice s)
  : AbstractBackA s
  ≔ d .fst

def abstract_back_param_a_law (s : AbstractBackComplete .base)
  (a : AbstractBackA s) (u : AbstractBackPick s a)
  : eq (AbstractBackA s)
      (abstract_back_param_a s (abstract_back_choice s a u)) a
  ≔ rfl.

def abstract_back_grid_choice_a (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x) (u : AbstractBackGridPick n x a)
  : eq (AbstractBackGridA n x)
      (param_map_n n AbstractBackComplete AbstractBackChoice AbstractBackA
         abstract_back_param_a (AbstractBackGridBase n x)
         (abstract_back_grid_choice n x a u)) a
  ≔ param_lift_projection n AbstractBackComplete AbstractBackA
      AbstractBackChoice AbstractBackPick abstract_back_choice
      abstract_back_param_a abstract_back_param_a_law
      (AbstractBackGridBase n x) a u

def abstract_back_a_child_map
  : FamMap (DecoratedFamily AbstractBackComplete AbstractBackA)
      FibrancyFamily
  ≔ (
  base ≔ s ↦ s .fst .mid .A (s .snd .fst) (s .snd .snd),
  fibre ≔ s z ↦ z .snd .snd .fst .id (s .snd .fst) (s .snd .snd))

{` The reverse child first component depends only on the A-input, even
before any choice of B-input or inverse-image paths. `}
def abstract_back_child_factor
  : eq
      (FamMap (DecoratedFamily AbstractBackComplete AbstractBackChoice)
         FibrancyFamily)
      (map_compose
         (DecoratedFamily AbstractBackComplete AbstractBackChoice)
         AbstractBackwardFamily FibrancyFamily abstract_back_child_map
         abstract_back_first_map)
      (map_compose
         (DecoratedFamily AbstractBackComplete AbstractBackChoice)
         (DecoratedFamily AbstractBackComplete AbstractBackA)
         FibrancyFamily
         (dec_change zero. AbstractBackComplete AbstractBackChoice
            AbstractBackA abstract_back_param_a) abstract_back_a_child_map)
  ≔ rfl.

def abstract_back_child_factor_n (n : Dim)
  : eq
      (FamMap (DecAt n AbstractBackComplete AbstractBackChoice)
         (boundary_n n FibrancyFamily))
      (map_compose (DecAt n AbstractBackComplete AbstractBackChoice)
         (boundary_n n AbstractBackwardFamily)
         (boundary_n n FibrancyFamily)
         (dec_apply_n n AbstractBackComplete AbstractBackwardFamily
            AbstractBackChoice abstract_back_child_map)
         (map_n n AbstractBackwardFamily FibrancyFamily
            abstract_back_first_map))
      (map_compose (DecAt n AbstractBackComplete AbstractBackChoice)
         (DecAt n AbstractBackComplete AbstractBackA)
         (boundary_n n FibrancyFamily)
         (dec_change n AbstractBackComplete AbstractBackChoice
            AbstractBackA abstract_back_param_a)
         (dec_apply_n n AbstractBackComplete FibrancyFamily AbstractBackA
            abstract_back_a_child_map))
  ≔ dec_factor_n n AbstractBackComplete AbstractBackwardFamily
      FibrancyFamily AbstractBackChoice AbstractBackA
      abstract_back_child_map abstract_back_first_map abstract_back_param_a
      abstract_back_a_child_map abstract_back_child_factor

def abstract_back_first_state (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  : (boundary_n n FibrancyFamily) .base
  ≔ (map_n n AbstractBackwardFamily FibrancyFamily abstract_back_first_map)
      .base s

def abstract_back_first_value (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  (z : (boundary_n n AbstractBackwardFamily) .fibre s)
  : (boundary_n n FibrancyFamily) .fibre (abstract_back_first_state n s)
  ≔ (map_n n AbstractBackwardFamily FibrancyFamily abstract_back_first_map)
      .fibre s z

def abstract_back_fixed_first (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x)
  : (boundary_n n FibrancyFamily) .base
  ≔ dec_eval n AbstractBackComplete FibrancyFamily AbstractBackA
      abstract_back_a_child_map (AbstractBackGridBase n x) a

{` At variable depth the factorisation is an outer equality of full
projected boundary states. It is not asserted to be judgmental. `}
def abstract_back_fixed_first_path (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x) (u : AbstractBackGridPick n x a)
  : eq ((boundary_n n FibrancyFamily) .base)
      (abstract_back_first_state n (abstract_back_grid_child n x a u))
      (abstract_back_fixed_first n x a)
  ≔
  let L ≔ DecAt n AbstractBackComplete AbstractBackChoice in
  let M ≔ DecAt n AbstractBackComplete AbstractBackA in
  let H ≔ boundary_n n AbstractBackwardFamily in
  let K ≔ boundary_n n FibrancyFamily in
  let v ≔ abstract_back_grid_choice n x a u in
  let b
    ≔ param_map_n n AbstractBackComplete AbstractBackChoice AbstractBackA
        abstract_back_param_a (AbstractBackGridBase n x) v in
  let g
    ≔ dec_apply_n n AbstractBackComplete FibrancyFamily AbstractBackA
        abstract_back_a_child_map in
  let p
    ≔ outer.ap (FamMap L K) (K .base)
        (m ↦ m .base (AbstractBackGridBase n x, v))
        (map_compose L H K
           (dec_apply_n n AbstractBackComplete AbstractBackwardFamily
              AbstractBackChoice abstract_back_child_map)
           (map_n n AbstractBackwardFamily FibrancyFamily
              abstract_back_first_map))
        (map_compose L M K
           (dec_change n AbstractBackComplete AbstractBackChoice
              AbstractBackA abstract_back_param_a) g)
        (abstract_back_child_factor_n n) in
  let q
    ≔ outer.ap (AbstractBackGridA n x) (K .base)
        (c ↦ abstract_back_fixed_first n x c) b a
        (abstract_back_grid_choice_a n x a u) in
  eq.cat (K .base)
    (abstract_back_first_state n (abstract_back_grid_child n x a u))
    (abstract_back_fixed_first n x b) (abstract_back_fixed_first n x a) p q

{` Transport only the projected first-component observation into the
fixed-A codomain. This makes the required-versus-selected path
available without assuming a full same-depth recursive filler. `}
def AbstractBackFixedValue (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x)
  : Type
  ≔ (boundary_n n FibrancyFamily) .fibre (abstract_back_fixed_first n x a)

def abstract_back_align_first (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x) (u : AbstractBackGridPick n x a)
  (v : (boundary_n n FibrancyFamily) .fibre
         (abstract_back_first_state n (abstract_back_grid_child n x a u)))
  : AbstractBackFixedValue n x a
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  outer.tr (K .base) (K .fibre)
    (abstract_back_first_state n (abstract_back_grid_child n x a u))
    (abstract_back_fixed_first n x a)
    (abstract_back_fixed_first_path n x a u) v

def abstract_back_aligned_first_path (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackGridB n x)
  (f : (s : (boundary_n n AbstractBackwardFamily) .base)
       → (boundary_n n FibrancyFamily) .fibre
           (abstract_back_first_state n s))
  : let a ≔ abstract_back_grid_inverse n x b in
    eq (AbstractBackFixedValue n x a)
      (abstract_back_align_first n x a (abstract_back_grid_required n x b)
         (f
            (abstract_back_grid_child n x a
               (abstract_back_grid_required n x b))))
      (abstract_back_align_first n x a (abstract_back_grid_selected n x a)
         (f
            (abstract_back_grid_child n x a
               (abstract_back_grid_selected n x a))))
  ≔
  let a ≔ abstract_back_grid_inverse n x b in
  let H : AbstractBackGridPick n x a → AbstractBackFixedValue n x a
    ≔ u ↦
      abstract_back_align_first n x a u
        (f (abstract_back_grid_child n x a u)) in
  outer.ap (AbstractBackGridPick n x a) (AbstractBackFixedValue n x a) H
    (abstract_back_grid_required n x b) (abstract_back_grid_selected n x a)
    (abstract_back_grid_path n x b)

{` Turn the common-codomain path into a path in the required state's
first fibre. The comparison recursion may consume this request as
state; no comparison witness is transported by this construction. `}
def abstract_back_required_child (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackGridB n x)
  : (boundary_n n AbstractBackwardFamily) .base
  ≔ abstract_back_grid_child n x (abstract_back_grid_inverse n x b)
      (abstract_back_grid_required n x b)

def AbstractBackFirstAt (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  : Type
  ≔ (boundary_n n FibrancyFamily) .fibre (abstract_back_first_state n s)

def AbstractBackFirstFill (n : Dim) : Type
  ≔ (s : (boundary_n n AbstractBackwardFamily) .base)
    → AbstractBackFirstAt n s

def abstract_back_unalign_first (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x) (u : AbstractBackGridPick n x a)
  (v : AbstractBackFixedValue n x a)
  : AbstractBackFirstAt n (abstract_back_grid_child n x a u)
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  let s ≔ abstract_back_first_state n (abstract_back_grid_child n x a u) in
  let t ≔ abstract_back_fixed_first n x a in
  outer.tr (K .base) (K .fibre) t s
    (eq.inv (K .base) s t (abstract_back_fixed_first_path n x a u)) v

def abstract_back_unalign_round (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (a : AbstractBackGridA n x) (u : AbstractBackGridPick n x a)
  (v : AbstractBackFirstAt n (abstract_back_grid_child n x a u))
  : eq (AbstractBackFirstAt n (abstract_back_grid_child n x a u))
      (abstract_back_unalign_first n x a u
         (abstract_back_align_first n x a u v)) v
  ≔
  let K ≔ boundary_n n FibrancyFamily in
  tr_inverse_round (K .base) (K .fibre)
    (abstract_back_first_state n (abstract_back_grid_child n x a u))
    (abstract_back_fixed_first n x a)
    (abstract_back_fixed_first_path n x a u) v

def abstract_back_required_first (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackGridB n x) (f : AbstractBackFirstFill n)
  : AbstractBackFirstAt n (abstract_back_required_child n x b)
  ≔
  let a ≔ abstract_back_grid_inverse n x b in
  let w ≔ abstract_back_grid_selected n x a in
  abstract_back_unalign_first n x a (abstract_back_grid_required n x b)
    (abstract_back_align_first n x a w
       (f (abstract_back_grid_child n x a w)))

def abstract_back_required_first_path (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackGridB n x) (f : AbstractBackFirstFill n)
  : eq (AbstractBackFirstAt n (abstract_back_required_child n x b))
      (f (abstract_back_required_child n x b))
      (abstract_back_required_first n x b f)
  ≔
  let a ≔ abstract_back_grid_inverse n x b in
  let u ≔ abstract_back_grid_required n x b in
  let w ≔ abstract_back_grid_selected n x a in
  let D ≔ AbstractBackFirstAt n (abstract_back_required_child n x b) in
  let v ≔ f (abstract_back_required_child n x b) in
  let g ≔ abstract_back_unalign_first n x a u in
  let t ≔ abstract_back_align_first n x a u v in
  let t'
    ≔ abstract_back_align_first n x a w
        (f (abstract_back_grid_child n x a w)) in
  eq.cat D v (g t) (g t')
    (eq.inv D (g t) v (abstract_back_unalign_round n x a u v))
    (outer.ap (AbstractBackFixedValue n x a) D g t t'
       (abstract_back_aligned_first_path n x b f))

def AbstractBackFirstRequest (n : Dim) (f : AbstractBackFirstFill n) : Type
  ≔ sig (
  state : (boundary_n n AbstractBackwardFamily) .base,
  first : AbstractBackFirstAt n state,
  path : eq (AbstractBackFirstAt n state) (f state) first )

def abstract_back_fresh_request (n : Dim) (f : AbstractBackFirstFill n)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackGridB n x)
  : AbstractBackFirstRequest n f
  ≔ (
  state ≔ abstract_back_required_child n x b,
  first ≔ abstract_back_required_first n x b f,
  path ≔ abstract_back_required_first_path n x b f)

def AbstractBackwardSplit (n : Dim)
  : OverSplit (boundary_n n AbstractBackwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n AbstractBackwardFamily FibrancyFamily
         abstract_back_first_map)
  ≔ dep_over_n n AbstractBackwardFamily FibrancyFamily
      abstract_back_dep_split

def AbstractBackCodeAt (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  (v : AbstractBackFirstAt n s)
  : Type
  ≔ AbstractBackwardSplit n .code s v

def abstract_back_pack (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  (v : AbstractBackFirstAt n s) (c : AbstractBackCodeAt n s v)
  : (boundary_n n AbstractBackwardFamily) .fibre s
  ≔ AbstractBackwardSplit n .equiv s .fro (v, c)

def abstract_back_pack_first (n : Dim)
  (s : (boundary_n n AbstractBackwardFamily) .base)
  (v : AbstractBackFirstAt n s) (c : AbstractBackCodeAt n s v)
  : eq (AbstractBackFirstAt n s)
      (abstract_back_first_value n s (abstract_back_pack n s v c)) v
  ≔ over_pack_first (boundary_n n AbstractBackwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n AbstractBackwardFamily FibrancyFamily
         abstract_back_first_map) (AbstractBackwardSplit n) s v c

def abstract_back_grid_required_law (n : Dim)
  (x : Cell ((boundary_n n AbstractBackwardFamily) .base))
  (b : AbstractBackGridB n x)
  : eq (DirectFreshParam n AbstractBackwardFamily AbstractBackChoice x)
      (abstract_back_grid_choice n x (abstract_back_grid_inverse n x b)
         (abstract_back_grid_required n x b))
      (param_map_n n AbstractBackComplete AbstractBackB AbstractBackChoice
         (s b ↦
          abstract_back_choice s (abstract_back_inverse s b)
            (abstract_back_required s b)) (AbstractBackGridBase n x) b)
  ≔ param_lift_over_map_law n AbstractBackComplete AbstractBackB
      AbstractBackA AbstractBackChoice AbstractBackPick
      abstract_back_inverse abstract_back_required abstract_back_choice
      (AbstractBackGridBase n x) b
