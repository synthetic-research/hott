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
def IdentityComparisonFibre (A : Type) : Type
  ≔ Pair (isFibrant A)
      (f ↦ Pair (isFibrant A) (g ↦ FibrancyComparison A A (id_eqv A) f g))

def IdentityComparisonFamily : Family ≔ (
  base ≔ Type,
  fibre ≔ IdentityComparisonFibre)

def identity_comparison_source
  : FamMap IdentityComparisonFamily FibrancyFamily
  ≔ (base ≔ A ↦ A, fibre ≔ A z ↦ z .fst)

def identity_comparison_target
  : FamMap IdentityComparisonFamily FibrancyFamily
  ≔ (base ≔ A ↦ A, fibre ≔ A z ↦ z .snd .fst)

def forward_identity_comparison
  : FamMap (FibrewiseSelfProduct ForwardFamily) IdentityComparisonFamily
  ≔ (
  base ≔ s ↦ s .B,
  fibre ≔ s z ↦ (
    z .fst .fst,
    (z .snd .fst,
     comparison_common_source (s .A) (s .B) (s .e) (s .Af) (z .fst .fst)
       (z .snd .fst) (z .fst .snd) (z .snd .snd))))

def backward_identity_comparison
  : FamMap (FibrewiseSelfProduct BackwardFamily) IdentityComparisonFamily
  ≔ (
  base ≔ s ↦ s .A,
  fibre ≔ s z ↦ (
    z .snd .fst,
    (z .fst .fst,
     comparison_common_target (s .A) (s .B) (s .e) (z .snd .fst)
       (z .fst .fst) (s .Bf) (z .snd .snd) (z .fst .snd))))

{` The full higher action takes independently prescribed witnesses
at the SAME higher boundary, retaining both complete first values. `}
def forward_identity_comparison_n (n : Dim)
  : FamMap (FibrewiseSelfProduct (boundary_n n ForwardFamily))
      (boundary_n n IdentityComparisonFamily)
  ≔ fibrewise_apply_n n ForwardFamily IdentityComparisonFamily
      forward_identity_comparison

def backward_identity_comparison_n (n : Dim)
  : FamMap (FibrewiseSelfProduct (boundary_n n BackwardFamily))
      (boundary_n n IdentityComparisonFamily)
  ≔ fibrewise_apply_n n BackwardFamily IdentityComparisonFamily
      backward_identity_comparison

def forward_identity_comparison_first_n (n : Dim)
  : let G ≔ boundary_n n ForwardFamily in
    let H ≔ boundary_n n IdentityComparisonFamily in
    let K ≔ boundary_n n FibrancyFamily in
    eq (FamMap (FibrewiseSelfProduct G) K)
      (map_compose (FibrewiseSelfProduct G) H K
         (forward_identity_comparison_n n)
         (map_n n IdentityComparisonFamily FibrancyFamily
            identity_comparison_source))
      (map_compose (FibrewiseSelfProduct G) G K (fibrewise_first G)
         (map_n n ForwardFamily FibrancyFamily forward_first))
  ≔ fibrewise_apply_first_n n ForwardFamily IdentityComparisonFamily
      FibrancyFamily forward_identity_comparison identity_comparison_source
      forward_first rfl.

def forward_identity_comparison_second_n (n : Dim)
  : let G ≔ boundary_n n ForwardFamily in
    let H ≔ boundary_n n IdentityComparisonFamily in
    let K ≔ boundary_n n FibrancyFamily in
    eq (FamMap (FibrewiseSelfProduct G) K)
      (map_compose (FibrewiseSelfProduct G) H K
         (forward_identity_comparison_n n)
         (map_n n IdentityComparisonFamily FibrancyFamily
            identity_comparison_target))
      (map_compose (FibrewiseSelfProduct G) G K (fibrewise_second G)
         (map_n n ForwardFamily FibrancyFamily forward_first))
  ≔ fibrewise_apply_second_n n ForwardFamily IdentityComparisonFamily
      FibrancyFamily forward_identity_comparison identity_comparison_target
      forward_first rfl.

def backward_identity_comparison_first_n (n : Dim)
  : let G ≔ boundary_n n BackwardFamily in
    let H ≔ boundary_n n IdentityComparisonFamily in
    let K ≔ boundary_n n FibrancyFamily in
    eq (FamMap (FibrewiseSelfProduct G) K)
      (map_compose (FibrewiseSelfProduct G) H K
         (backward_identity_comparison_n n)
         (map_n n IdentityComparisonFamily FibrancyFamily
            identity_comparison_source))
      (map_compose (FibrewiseSelfProduct G) G K (fibrewise_second G)
         (map_n n BackwardFamily FibrancyFamily backward_first))
  ≔ fibrewise_apply_second_n n BackwardFamily IdentityComparisonFamily
      FibrancyFamily backward_identity_comparison
      identity_comparison_source backward_first rfl.

def backward_identity_comparison_second_n (n : Dim)
  : let G ≔ boundary_n n BackwardFamily in
    let H ≔ boundary_n n IdentityComparisonFamily in
    let K ≔ boundary_n n FibrancyFamily in
    eq (FamMap (FibrewiseSelfProduct G) K)
      (map_compose (FibrewiseSelfProduct G) H K
         (backward_identity_comparison_n n)
         (map_n n IdentityComparisonFamily FibrancyFamily
            identity_comparison_target))
      (map_compose (FibrewiseSelfProduct G) G K (fibrewise_first G)
         (map_n n BackwardFamily FibrancyFamily backward_first))
  ≔ fibrewise_apply_first_n n BackwardFamily IdentityComparisonFamily
      FibrancyFamily backward_identity_comparison
      identity_comparison_target backward_first rfl.

{` The self-cancellation comparison and its actual recursive observational
coherence with comparison_refl are retained together, not an assumed equality of codata. `}
def SelfComparisonCoherenceFibre (A : Type) : Type
  ≔ Pair (isFibrant A)
      (f ↦
       Pair (Comparison (IdentityComparisonState A f f))
         (k ↦
          ComparisonObsEq (IdentityComparisonState A f f) k
            (comparison_refl A f)))

def SelfComparisonCoherenceFamily : Family ≔ (
  base ≔ Type,
  fibre ≔ SelfComparisonCoherenceFibre)

def self_comparison_coherence_raw
  : FamMap SelfComparisonCoherenceFamily IdentityComparisonFamily
  ≔ (base ≔ A ↦ A, fibre ≔ A z ↦ (z .fst, (z .fst, z .snd .fst)))

def self_comparison_coherence_refl
  : FamMap SelfComparisonCoherenceFamily IdentityComparisonFamily
  ≔ (
  base ≔ A ↦ A,
  fibre ≔ A z ↦ (z .fst, (z .fst, comparison_refl A (z .fst))))

def forward_self_comparison_coherence
  : FamMap ForwardFamily SelfComparisonCoherenceFamily
  ≔ (
  base ≔ s ↦ s .B,
  fibre ≔ s z ↦ (
    z .fst,
    (forward_self_comparison s z, forward_self_comparison_obs s z)))

def backward_self_comparison_coherence
  : FamMap BackwardFamily SelfComparisonCoherenceFamily
  ≔ (
  base ≔ s ↦ s .A,
  fibre ≔ s z ↦ (
    z .fst,
    (backward_self_comparison s z, backward_self_comparison_obs s z)))

{` Composition with the self-comparison coherence projection respects the
entire boundary map. The result supplies the compatible self-comparison
coherence data on all the prescribed diagonal faces, not new coherent
fillers. `}
def forward_identity_comparison_diagonal_n (n : Dim)
  : let G ≔ boundary_n n ForwardFamily in
    let H ≔ boundary_n n SelfComparisonCoherenceFamily in
    let K ≔ boundary_n n IdentityComparisonFamily in
    eq (FamMap G K)
      (map_compose G (FibrewiseSelfProduct G) K (fibrewise_diagonal G)
         (forward_identity_comparison_n n))
      (map_compose G H K
         (map_n n ForwardFamily SelfComparisonCoherenceFamily
            forward_self_comparison_coherence)
         (map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
            self_comparison_coherence_raw))
  ≔
  let G ≔ boundary_n n ForwardFamily in
  let H ≔ boundary_n n SelfComparisonCoherenceFamily in
  let K ≔ boundary_n n IdentityComparisonFamily in
  let x
    ≔ map_compose G (FibrewiseSelfProduct G) K (fibrewise_diagonal G)
        (forward_identity_comparison_n n) in
  let y
    ≔ map_n n ForwardFamily IdentityComparisonFamily
        (map_compose ForwardFamily (FibrewiseSelfProduct ForwardFamily)
           IdentityComparisonFamily (fibrewise_diagonal ForwardFamily)
           forward_identity_comparison) in
  let z
    ≔ map_compose G H K
        (map_n n ForwardFamily SelfComparisonCoherenceFamily
           forward_self_comparison_coherence)
        (map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
           self_comparison_coherence_raw) in
  eq.cat (FamMap G K) x y z
    (fibrewise_apply_diagonal_n n ForwardFamily IdentityComparisonFamily
       forward_identity_comparison)
    (map_compose_n n ForwardFamily SelfComparisonCoherenceFamily
       IdentityComparisonFamily forward_self_comparison_coherence
       self_comparison_coherence_raw)

{` Every prescribed boundary face now carries the compatible
self-comparison coherence data obtained from the original comparison
boundary. `}
def forward_identity_comparison_base_path (n : Dim)
  (s : (boundary_n n ForwardFamily) .base)
  : eq ((boundary_n n IdentityComparisonFamily) .base)
      (forward_identity_comparison_n n .base s)
      ((map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
          self_comparison_coherence_raw) .base
         ((map_n n ForwardFamily SelfComparisonCoherenceFamily
             forward_self_comparison_coherence) .base s))
  ≔
  let G ≔ boundary_n n ForwardFamily in
  let H ≔ boundary_n n SelfComparisonCoherenceFamily in
  let K ≔ boundary_n n IdentityComparisonFamily in
  outer.ap (FamMap G K) (K .base) (m ↦ m .base s)
    (map_compose G (FibrewiseSelfProduct G) K (fibrewise_diagonal G)
       (forward_identity_comparison_n n))
    (map_compose G H K
       (map_n n ForwardFamily SelfComparisonCoherenceFamily
          forward_self_comparison_coherence)
       (map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
          self_comparison_coherence_raw))
    (forward_identity_comparison_diagonal_n n)

def forward_identity_comparison_aligned (n : Dim)
  (s : (boundary_n n ForwardFamily) .base)
  (u v : (boundary_n n ForwardFamily) .fibre s)
  : (boundary_n n IdentityComparisonFamily) .fibre
      ((map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
          self_comparison_coherence_raw) .base
         ((map_n n ForwardFamily SelfComparisonCoherenceFamily
             forward_self_comparison_coherence) .base s))
  ≔ outer.tr ((boundary_n n IdentityComparisonFamily) .base)
      ((boundary_n n IdentityComparisonFamily) .fibre)
      (forward_identity_comparison_n n .base s)
      ((map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
          self_comparison_coherence_raw) .base
         ((map_n n ForwardFamily SelfComparisonCoherenceFamily
             forward_self_comparison_coherence) .base s))
      (forward_identity_comparison_base_path n s)
      (forward_identity_comparison_n n .fibre s (u, v))

def backward_identity_comparison_diagonal_n (n : Dim)
  : let G ≔ boundary_n n BackwardFamily in
    let H ≔ boundary_n n SelfComparisonCoherenceFamily in
    let K ≔ boundary_n n IdentityComparisonFamily in
    eq (FamMap G K)
      (map_compose G (FibrewiseSelfProduct G) K (fibrewise_diagonal G)
         (backward_identity_comparison_n n))
      (map_compose G H K
         (map_n n BackwardFamily SelfComparisonCoherenceFamily
            backward_self_comparison_coherence)
         (map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
            self_comparison_coherence_raw))
  ≔
  let G ≔ boundary_n n BackwardFamily in
  let H ≔ boundary_n n SelfComparisonCoherenceFamily in
  let K ≔ boundary_n n IdentityComparisonFamily in
  let x
    ≔ map_compose G (FibrewiseSelfProduct G) K (fibrewise_diagonal G)
        (backward_identity_comparison_n n) in
  let y
    ≔ map_n n BackwardFamily IdentityComparisonFamily
        (map_compose BackwardFamily (FibrewiseSelfProduct BackwardFamily)
           IdentityComparisonFamily (fibrewise_diagonal BackwardFamily)
           backward_identity_comparison) in
  let z
    ≔ map_compose G H K
        (map_n n BackwardFamily SelfComparisonCoherenceFamily
           backward_self_comparison_coherence)
        (map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
           self_comparison_coherence_raw) in
  eq.cat (FamMap G K) x y z
    (fibrewise_apply_diagonal_n n BackwardFamily IdentityComparisonFamily
       backward_identity_comparison)
    (map_compose_n n BackwardFamily SelfComparisonCoherenceFamily
       IdentityComparisonFamily backward_self_comparison_coherence
       self_comparison_coherence_raw)

{` Every prescribed boundary face now carries the compatible
self-comparison coherence data obtained from the original comparison
boundary. `}
def backward_identity_comparison_base_path (n : Dim)
  (s : (boundary_n n BackwardFamily) .base)
  : eq ((boundary_n n IdentityComparisonFamily) .base)
      (backward_identity_comparison_n n .base s)
      ((map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
          self_comparison_coherence_raw) .base
         ((map_n n BackwardFamily SelfComparisonCoherenceFamily
             backward_self_comparison_coherence) .base s))
  ≔
  let G ≔ boundary_n n BackwardFamily in
  let H ≔ boundary_n n SelfComparisonCoherenceFamily in
  let K ≔ boundary_n n IdentityComparisonFamily in
  outer.ap (FamMap G K) (K .base) (m ↦ m .base s)
    (map_compose G (FibrewiseSelfProduct G) K (fibrewise_diagonal G)
       (backward_identity_comparison_n n))
    (map_compose G H K
       (map_n n BackwardFamily SelfComparisonCoherenceFamily
          backward_self_comparison_coherence)
       (map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
          self_comparison_coherence_raw))
    (backward_identity_comparison_diagonal_n n)

def backward_identity_comparison_aligned (n : Dim)
  (s : (boundary_n n BackwardFamily) .base)
  (u v : (boundary_n n BackwardFamily) .fibre s)
  : (boundary_n n IdentityComparisonFamily) .fibre
      ((map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
          self_comparison_coherence_raw) .base
         ((map_n n BackwardFamily SelfComparisonCoherenceFamily
             backward_self_comparison_coherence) .base s))
  ≔ outer.tr ((boundary_n n IdentityComparisonFamily) .base)
      ((boundary_n n IdentityComparisonFamily) .fibre)
      (backward_identity_comparison_n n .base s)
      ((map_n n SelfComparisonCoherenceFamily IdentityComparisonFamily
          self_comparison_coherence_raw) .base
         ((map_n n BackwardFamily SelfComparisonCoherenceFamily
             backward_self_comparison_coherence) .base s))
      (backward_identity_comparison_base_path n s)
      (backward_identity_comparison_n n .fibre s (u, v))
