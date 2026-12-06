import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/parameter_factor"
import "../boundary/fibrewise_self_product"
import "comparison_tower"
import "comparison_decomposition"
import "fresh_first_factor"
import "forward"
import "backward"
import "identity_comparison"
import "backward_specs"
import "comparison_observations"
import "self_cancellation"
import "relative_identity_comparison"
import "identity_action_tower"

{` The complete calibration, including both first witnesses. `}
def IdentityFibre (A : Type) : Type
  ≔ Pair (isFibrant A)
      (f ↦ Pair (isFibrant A) (g ↦ FibIso A A (id_eqv A) f g))

def IdentityFamily : Family ≔ (base ≔ Type, fibre ≔ IdentityFibre)

def calibration_first : FamMap IdentityFamily FibrancyFamily ≔ (
  base ≔ A ↦ A,
  fibre ≔ A z ↦ z .fst)

def calibration_second : FamMap IdentityFamily FibrancyFamily ≔ (
  base ≔ A ↦ A,
  fibre ≔ A z ↦ z .snd .fst)

def forward_calibration : FamMap (TwinFamily ForwardFamily) IdentityFamily
  ≔ (
  base ≔ s ↦ s .B,
  fibre ≔ s z ↦ (
    z .fst .fst,
    (z .snd .fst,
     fib_common_source (s .A) (s .B) (s .e) (s .Af) (z .fst .fst)
       (z .snd .fst) (z .fst .snd) (z .snd .snd))))

def backward_calibration
  : FamMap (TwinFamily BackwardFamily) IdentityFamily
  ≔ (
  base ≔ s ↦ s .A,
  fibre ≔ s z ↦ (
    z .snd .fst,
    (z .fst .fst,
     fib_common_target (s .A) (s .B) (s .e) (z .snd .fst) (z .fst .fst)
       (s .Bf) (z .snd .snd) (z .fst .snd))))

{` The full higher action takes independently prescribed witnesses
at the SAME higher boundary, retaining both complete first values. `}
def forward_calibration_n (n : Dim)
  : FamMap (TwinFamily (boundary_n n ForwardFamily))
      (boundary_n n IdentityFamily)
  ≔ twin_apply_n n ForwardFamily IdentityFamily forward_calibration

def backward_calibration_n (n : Dim)
  : FamMap (TwinFamily (boundary_n n BackwardFamily))
      (boundary_n n IdentityFamily)
  ≔ twin_apply_n n BackwardFamily IdentityFamily backward_calibration

def forward_calibration_first_n (n : Dim)
  : let G ≔ boundary_n n ForwardFamily in
    let H ≔ boundary_n n IdentityFamily in
    let K ≔ boundary_n n FibrancyFamily in
    eq (FamMap (TwinFamily G) K)
      (map_compose (TwinFamily G) H K (forward_calibration_n n)
         (map_n n IdentityFamily FibrancyFamily calibration_first))
      (map_compose (TwinFamily G) G K (twin_first G)
         (map_n n ForwardFamily FibrancyFamily forward_first))
  ≔ twin_apply_first_n n ForwardFamily IdentityFamily FibrancyFamily
      forward_calibration calibration_first forward_first rfl.

def forward_calibration_second_n (n : Dim)
  : let G ≔ boundary_n n ForwardFamily in
    let H ≔ boundary_n n IdentityFamily in
    let K ≔ boundary_n n FibrancyFamily in
    eq (FamMap (TwinFamily G) K)
      (map_compose (TwinFamily G) H K (forward_calibration_n n)
         (map_n n IdentityFamily FibrancyFamily calibration_second))
      (map_compose (TwinFamily G) G K (twin_second G)
         (map_n n ForwardFamily FibrancyFamily forward_first))
  ≔ twin_apply_second_n n ForwardFamily IdentityFamily FibrancyFamily
      forward_calibration calibration_second forward_first rfl.

def backward_calibration_first_n (n : Dim)
  : let G ≔ boundary_n n BackwardFamily in
    let H ≔ boundary_n n IdentityFamily in
    let K ≔ boundary_n n FibrancyFamily in
    eq (FamMap (TwinFamily G) K)
      (map_compose (TwinFamily G) H K (backward_calibration_n n)
         (map_n n IdentityFamily FibrancyFamily calibration_first))
      (map_compose (TwinFamily G) G K (twin_second G)
         (map_n n BackwardFamily FibrancyFamily backward_first))
  ≔ twin_apply_second_n n BackwardFamily IdentityFamily FibrancyFamily
      backward_calibration calibration_first backward_first rfl.

def backward_calibration_second_n (n : Dim)
  : let G ≔ boundary_n n BackwardFamily in
    let H ≔ boundary_n n IdentityFamily in
    let K ≔ boundary_n n FibrancyFamily in
    eq (FamMap (TwinFamily G) K)
      (map_compose (TwinFamily G) H K (backward_calibration_n n)
         (map_n n IdentityFamily FibrancyFamily calibration_second))
      (map_compose (TwinFamily G) G K (twin_first G)
         (map_n n BackwardFamily FibrancyFamily backward_first))
  ≔ twin_apply_first_n n BackwardFamily IdentityFamily FibrancyFamily
      backward_calibration calibration_second backward_first rfl.

{` The self-cancellation code and its actual recursive observational
normalization are retained together, not an assumed equality of codata. `}
def NormalizationFibre (A : Type) : Type
  ≔ Pair (isFibrant A)
      (f ↦
       Pair (Code (IdentityCodeState A f f))
         (k ↦ CodeObsEq (IdentityCodeState A f f) k (fib_id_compare A f)))

def NormalizationFamily : Family ≔ (
  base ≔ Type,
  fibre ≔ NormalizationFibre)

def normalization_raw : FamMap NormalizationFamily IdentityFamily ≔ (
  base ≔ A ↦ A,
  fibre ≔ A z ↦ (z .fst, (z .fst, z .snd .fst)))

def normalization_identity : FamMap NormalizationFamily IdentityFamily ≔ (
  base ≔ A ↦ A,
  fibre ≔ A z ↦ (z .fst, (z .fst, fib_id_compare A (z .fst))))

def forward_normalization : FamMap ForwardFamily NormalizationFamily ≔ (
  base ≔ s ↦ s .B,
  fibre ≔ s z ↦ (z .fst, (forward_self_code s z, forward_self_obs s z)))

def backward_normalization : FamMap BackwardFamily NormalizationFamily ≔ (
  base ≔ s ↦ s .A,
  fibre ≔ s z ↦ (z .fst, (backward_self_code s z, backward_self_obs s z)))

{` Composition with the normalization projection respects the entire
boundary map. The result supplies the compatible normalization data
on all the prescribed diagonal faces, not new normalized fillers. `}
def forward_calibration_diagonal_n (n : Dim)
  : let G ≔ boundary_n n ForwardFamily in
    let H ≔ boundary_n n NormalizationFamily in
    let K ≔ boundary_n n IdentityFamily in
    eq (FamMap G K)
      (map_compose G (TwinFamily G) K (twin_diagonal G)
         (forward_calibration_n n))
      (map_compose G H K
         (map_n n ForwardFamily NormalizationFamily forward_normalization)
         (map_n n NormalizationFamily IdentityFamily normalization_raw))
  ≔
  let G ≔ boundary_n n ForwardFamily in
  let H ≔ boundary_n n NormalizationFamily in
  let K ≔ boundary_n n IdentityFamily in
  let x
    ≔ map_compose G (TwinFamily G) K (twin_diagonal G)
        (forward_calibration_n n) in
  let y
    ≔ map_n n ForwardFamily IdentityFamily
        (map_compose ForwardFamily (TwinFamily ForwardFamily)
           IdentityFamily (twin_diagonal ForwardFamily) forward_calibration)
    in
  let z
    ≔ map_compose G H K
        (map_n n ForwardFamily NormalizationFamily forward_normalization)
        (map_n n NormalizationFamily IdentityFamily normalization_raw) in
  eq.cat (FamMap G K) x y z
    (twin_apply_diagonal_n n ForwardFamily IdentityFamily
       forward_calibration)
    (map_compose_n n ForwardFamily NormalizationFamily IdentityFamily
       forward_normalization normalization_raw)

{` Every prescribed boundary face now carries the compatible
normalization data obtained from the original comparison boundary. `}
def forward_calibration_base_path (n : Dim)
  (s : (boundary_n n ForwardFamily) .base)
  : eq ((boundary_n n IdentityFamily) .base)
      (forward_calibration_n n .base s)
      ((map_n n NormalizationFamily IdentityFamily normalization_raw) .base
         ((map_n n ForwardFamily NormalizationFamily forward_normalization)
            .base s))
  ≔
  let G ≔ boundary_n n ForwardFamily in
  let H ≔ boundary_n n NormalizationFamily in
  let K ≔ boundary_n n IdentityFamily in
  outer.ap (FamMap G K) (K .base) (m ↦ m .base s)
    (map_compose G (TwinFamily G) K (twin_diagonal G)
       (forward_calibration_n n))
    (map_compose G H K
       (map_n n ForwardFamily NormalizationFamily forward_normalization)
       (map_n n NormalizationFamily IdentityFamily normalization_raw))
    (forward_calibration_diagonal_n n)

def forward_calibration_aligned (n : Dim)
  (s : (boundary_n n ForwardFamily) .base)
  (u v : (boundary_n n ForwardFamily) .fibre s)
  : (boundary_n n IdentityFamily) .fibre
      ((map_n n NormalizationFamily IdentityFamily normalization_raw) .base
         ((map_n n ForwardFamily NormalizationFamily forward_normalization)
            .base s))
  ≔ outer.tr ((boundary_n n IdentityFamily) .base)
      ((boundary_n n IdentityFamily) .fibre)
      (forward_calibration_n n .base s)
      ((map_n n NormalizationFamily IdentityFamily normalization_raw) .base
         ((map_n n ForwardFamily NormalizationFamily forward_normalization)
            .base s)) (forward_calibration_base_path n s)
      (forward_calibration_n n .fibre s (u, v))

def backward_calibration_diagonal_n (n : Dim)
  : let G ≔ boundary_n n BackwardFamily in
    let H ≔ boundary_n n NormalizationFamily in
    let K ≔ boundary_n n IdentityFamily in
    eq (FamMap G K)
      (map_compose G (TwinFamily G) K (twin_diagonal G)
         (backward_calibration_n n))
      (map_compose G H K
         (map_n n BackwardFamily NormalizationFamily backward_normalization)
         (map_n n NormalizationFamily IdentityFamily normalization_raw))
  ≔
  let G ≔ boundary_n n BackwardFamily in
  let H ≔ boundary_n n NormalizationFamily in
  let K ≔ boundary_n n IdentityFamily in
  let x
    ≔ map_compose G (TwinFamily G) K (twin_diagonal G)
        (backward_calibration_n n) in
  let y
    ≔ map_n n BackwardFamily IdentityFamily
        (map_compose BackwardFamily (TwinFamily BackwardFamily)
           IdentityFamily (twin_diagonal BackwardFamily)
           backward_calibration) in
  let z
    ≔ map_compose G H K
        (map_n n BackwardFamily NormalizationFamily backward_normalization)
        (map_n n NormalizationFamily IdentityFamily normalization_raw) in
  eq.cat (FamMap G K) x y z
    (twin_apply_diagonal_n n BackwardFamily IdentityFamily
       backward_calibration)
    (map_compose_n n BackwardFamily NormalizationFamily IdentityFamily
       backward_normalization normalization_raw)

{` Every prescribed boundary face now carries the compatible
normalization data obtained from the original comparison boundary. `}
def backward_calibration_base_path (n : Dim)
  (s : (boundary_n n BackwardFamily) .base)
  : eq ((boundary_n n IdentityFamily) .base)
      (backward_calibration_n n .base s)
      ((map_n n NormalizationFamily IdentityFamily normalization_raw) .base
         ((map_n n BackwardFamily NormalizationFamily
             backward_normalization) .base s))
  ≔
  let G ≔ boundary_n n BackwardFamily in
  let H ≔ boundary_n n NormalizationFamily in
  let K ≔ boundary_n n IdentityFamily in
  outer.ap (FamMap G K) (K .base) (m ↦ m .base s)
    (map_compose G (TwinFamily G) K (twin_diagonal G)
       (backward_calibration_n n))
    (map_compose G H K
       (map_n n BackwardFamily NormalizationFamily backward_normalization)
       (map_n n NormalizationFamily IdentityFamily normalization_raw))
    (backward_calibration_diagonal_n n)

def backward_calibration_aligned (n : Dim)
  (s : (boundary_n n BackwardFamily) .base)
  (u v : (boundary_n n BackwardFamily) .fibre s)
  : (boundary_n n IdentityFamily) .fibre
      ((map_n n NormalizationFamily IdentityFamily normalization_raw) .base
         ((map_n n BackwardFamily NormalizationFamily
             backward_normalization) .base s))
  ≔ outer.tr ((boundary_n n IdentityFamily) .base)
      ((boundary_n n IdentityFamily) .fibre)
      (backward_calibration_n n .base s)
      ((map_n n NormalizationFamily IdentityFamily normalization_raw) .base
         ((map_n n BackwardFamily NormalizationFamily
             backward_normalization) .base s))
      (backward_calibration_base_path n s)
      (backward_calibration_n n .fibre s (u, v))
