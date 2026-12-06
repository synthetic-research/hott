import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/parameter_factor"
import "forward"
import "backward"
import "comparison_tower"
import "comparison_decomposition"
import "fresh_first_factor"
import "identity_action_tower"
import "comparison_observations"
import "comparison_endpoint_replacement"

{` Replace the two endpoint comparison codes of an actual full
relative comparison, holding all first fibrancy data fixed. `}
def forward_comparison_state (s : ForwardState) (f : isFibrant (s .B))
  : ComparisonState
  ≔ (A ≔ s .A, B ≔ s .B, e ≔ s .e, Af ≔ s .Af, Bf ≔ f)

def backward_comparison_state (s : BackwardState) (f : isFibrant (s .A))
  : ComparisonState
  ≔ (A ≔ s .A, B ≔ s .B, e ≔ s .e, Af ≔ f, Bf ≔ s .Bf)

def ForwardReplacementState : Type ≔ sig (
  r : BoundaryBase ForwardFamily,
  v0 : Comparison (forward_comparison_state (r .s0) (r .z0 .fst)),
  v1 : Comparison (forward_comparison_state (r .s1) (r .z1 .fst)),
  h0 : ComparisonObsEq (forward_comparison_state (r .s0) (r .z0 .fst))
         (r .z0 .snd) v0,
  h1 : ComparisonObsEq (forward_comparison_state (r .s1) (r .z1 .fst))
         (r .z1 .snd) v1 )

def ForwardReplacementFamily : Family ≔ (
  base ≔ ForwardReplacementState,
  fibre ≔ p ↦ BoundaryFibre ForwardFamily (p .r))

def forward_replacement_old
  : FamMap ForwardReplacementFamily (boundary_family ForwardFamily)
  ≔ (base ≔ p ↦ p .r, fibre ≔ p z ↦ z)

def forward_replacement_base (p : ForwardReplacementState)
  : BoundaryBase ForwardFamily
  ≔ (
  s0 ≔ p .r .s0,
  s1 ≔ p .r .s1,
  s2 ≔ p .r .s2,
  z0 ≔ (p .r .z0 .fst, p .v0),
  z1 ≔ (p .r .z1 .fst, p .v1))

def forward_replacement_new
  : FamMap ForwardReplacementFamily (boundary_family ForwardFamily)
  ≔ (
  base ≔ forward_replacement_base,
  fibre ≔ p z ↦ (
    z .fst,
    replace_comparison_endpoints
      (forward_comparison_state (p .r .s0) (p .r .z0 .fst))
      (forward_comparison_state (p .r .s1) (p .r .z1 .fst))
      (rel forward_comparison_state (p .r .s2) (z .fst)) (p .r .z0 .snd)
      (p .r .z1 .snd) (p .v0) (p .v1) (p .h0) (p .h1) (z .snd)))

{` Equality of the entire first-projection maps, including the
prescribed boundary first values, holds by conversion. `}
def forward_replacement_first_law
  : eq (FamMap ForwardReplacementFamily (boundary_family FibrancyFamily))
      (map_compose ForwardReplacementFamily (boundary_family ForwardFamily)
         (boundary_family FibrancyFamily) forward_replacement_old
         (map_boundary ForwardFamily FibrancyFamily forward_first))
      (map_compose ForwardReplacementFamily (boundary_family ForwardFamily)
         (boundary_family FibrancyFamily) forward_replacement_new
         (map_boundary ForwardFamily FibrancyFamily forward_first))
  ≔ rfl.

{` Retain all higher actions of the endpoint replacements. At n
additional boundary axes this is the image of the supplied patch
data, not arbitrary incompatible substitutions on all faces. `}
def forward_replacement_n (n : Dim)
  : FamMap (boundary_n n ForwardReplacementFamily)
      (boundary_n n (boundary_family ForwardFamily))
  ≔ map_n n ForwardReplacementFamily (boundary_family ForwardFamily)
      forward_replacement_new

def forward_replacement_first_n (n : Dim)
  : let G ≔ ForwardReplacementFamily in
    let H ≔ boundary_family ForwardFamily in
    let K ≔ boundary_family FibrancyFamily in
    let m ≔ map_boundary ForwardFamily FibrancyFamily forward_first in
    eq (FamMap (boundary_n n G) (boundary_n n K))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (map_n n G H forward_replacement_old) (map_n n H K m))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (forward_replacement_n n) (map_n n H K m))
  ≔
  let G ≔ ForwardReplacementFamily in
  let H ≔ boundary_family ForwardFamily in
  let K ≔ boundary_family FibrancyFamily in
  let m ≔ map_boundary ForwardFamily FibrancyFamily forward_first in
  let D ≔ FamMap (boundary_n n G) (boundary_n n K) in
  let u
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (map_n n G H forward_replacement_old) (map_n n H K m) in
  let v ≔ map_n n G K (map_compose G H K forward_replacement_old m) in
  let w
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (forward_replacement_n n) (map_n n H K m) in
  eq.cat D u v w
    (eq.inv D v u (map_compose_n n G H K forward_replacement_old m))
    (map_compose_n n G H K forward_replacement_new m)

def BackwardReplacementState : Type ≔ sig (
  r : BoundaryBase BackwardFamily,
  v0 : Comparison (backward_comparison_state (r .s0) (r .z0 .fst)),
  v1 : Comparison (backward_comparison_state (r .s1) (r .z1 .fst)),
  h0 : ComparisonObsEq (backward_comparison_state (r .s0) (r .z0 .fst))
         (r .z0 .snd) v0,
  h1 : ComparisonObsEq (backward_comparison_state (r .s1) (r .z1 .fst))
         (r .z1 .snd) v1 )

def BackwardReplacementFamily : Family ≔ (
  base ≔ BackwardReplacementState,
  fibre ≔ p ↦ BoundaryFibre BackwardFamily (p .r))

def backward_replacement_old
  : FamMap BackwardReplacementFamily (boundary_family BackwardFamily)
  ≔ (base ≔ p ↦ p .r, fibre ≔ p z ↦ z)

def backward_replacement_base (p : BackwardReplacementState)
  : BoundaryBase BackwardFamily
  ≔ (
  s0 ≔ p .r .s0,
  s1 ≔ p .r .s1,
  s2 ≔ p .r .s2,
  z0 ≔ (p .r .z0 .fst, p .v0),
  z1 ≔ (p .r .z1 .fst, p .v1))

def backward_replacement_new
  : FamMap BackwardReplacementFamily (boundary_family BackwardFamily)
  ≔ (
  base ≔ backward_replacement_base,
  fibre ≔ p z ↦ (
    z .fst,
    replace_comparison_endpoints
      (backward_comparison_state (p .r .s0) (p .r .z0 .fst))
      (backward_comparison_state (p .r .s1) (p .r .z1 .fst))
      (rel backward_comparison_state (p .r .s2) (z .fst)) (p .r .z0 .snd)
      (p .r .z1 .snd) (p .v0) (p .v1) (p .h0) (p .h1) (z .snd)))

{` Equality of the entire first-projection maps, including the
prescribed boundary first values, holds by conversion. `}
def backward_replacement_first_law
  : eq (FamMap BackwardReplacementFamily (boundary_family FibrancyFamily))
      (map_compose BackwardReplacementFamily
         (boundary_family BackwardFamily) (boundary_family FibrancyFamily)
         backward_replacement_old
         (map_boundary BackwardFamily FibrancyFamily backward_first))
      (map_compose BackwardReplacementFamily
         (boundary_family BackwardFamily) (boundary_family FibrancyFamily)
         backward_replacement_new
         (map_boundary BackwardFamily FibrancyFamily backward_first))
  ≔ rfl.

{` Retain all higher actions of the endpoint replacements. At n
additional boundary axes this is the image of the supplied patch
data, not arbitrary incompatible substitutions on all faces. `}
def backward_replacement_n (n : Dim)
  : FamMap (boundary_n n BackwardReplacementFamily)
      (boundary_n n (boundary_family BackwardFamily))
  ≔ map_n n BackwardReplacementFamily (boundary_family BackwardFamily)
      backward_replacement_new

def backward_replacement_first_n (n : Dim)
  : let G ≔ BackwardReplacementFamily in
    let H ≔ boundary_family BackwardFamily in
    let K ≔ boundary_family FibrancyFamily in
    let m ≔ map_boundary BackwardFamily FibrancyFamily backward_first in
    eq (FamMap (boundary_n n G) (boundary_n n K))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (map_n n G H backward_replacement_old) (map_n n H K m))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (backward_replacement_n n) (map_n n H K m))
  ≔
  let G ≔ BackwardReplacementFamily in
  let H ≔ boundary_family BackwardFamily in
  let K ≔ boundary_family FibrancyFamily in
  let m ≔ map_boundary BackwardFamily FibrancyFamily backward_first in
  let D ≔ FamMap (boundary_n n G) (boundary_n n K) in
  let u
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (map_n n G H backward_replacement_old) (map_n n H K m) in
  let v ≔ map_n n G K (map_compose G H K backward_replacement_old m) in
  let w
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (backward_replacement_n n) (map_n n H K m) in
  eq.cat D u v w
    (eq.inv D v u (map_compose_n n G H K backward_replacement_old m))
    (map_compose_n n G H K backward_replacement_new m)
