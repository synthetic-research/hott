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
def forward_code_state (s : ForwardState) (f : isFibrant (s .B))
  : CodeState
  ≔ (A ≔ s .A, B ≔ s .B, e ≔ s .e, Af ≔ s .Af, Bf ≔ f)

def backward_code_state (s : BackState) (f : isFibrant (s .A)) : CodeState
  ≔ (A ≔ s .A, B ≔ s .B, e ≔ s .e, Af ≔ f, Bf ≔ s .Bf)

def ForwardPatchState : Type ≔ sig (
  r : BoundaryBase ForwardFamily,
  v0 : Code (forward_code_state (r .s0) (r .z0 .fst)),
  v1 : Code (forward_code_state (r .s1) (r .z1 .fst)),
  h0 : CodeObsEq (forward_code_state (r .s0) (r .z0 .fst)) (r .z0 .snd) v0,
  h1 : CodeObsEq (forward_code_state (r .s1) (r .z1 .fst)) (r .z1 .snd) v1 )

def ForwardPatchFamily : Family ≔ (
  base ≔ ForwardPatchState,
  fibre ≔ p ↦ BoundaryFibre ForwardFamily (p .r))

def forward_patch_old
  : FamMap ForwardPatchFamily (boundary_family ForwardFamily)
  ≔ (base ≔ p ↦ p .r, fibre ≔ p z ↦ z)

def forward_patch_base (p : ForwardPatchState) : BoundaryBase ForwardFamily
  ≔ (
  s0 ≔ p .r .s0,
  s1 ≔ p .r .s1,
  s2 ≔ p .r .s2,
  z0 ≔ (p .r .z0 .fst, p .v0),
  z1 ≔ (p .r .z1 .fst, p .v1))

def forward_patch_new
  : FamMap ForwardPatchFamily (boundary_family ForwardFamily)
  ≔ (
  base ≔ forward_patch_base,
  fibre ≔ p z ↦ (
    z .fst,
    replace_code_bridge (forward_code_state (p .r .s0) (p .r .z0 .fst))
      (forward_code_state (p .r .s1) (p .r .z1 .fst))
      (rel forward_code_state (p .r .s2) (z .fst)) (p .r .z0 .snd)
      (p .r .z1 .snd) (p .v0) (p .v1) (p .h0) (p .h1) (z .snd)))

{` Equality of the entire first-projection maps, including the
prescribed boundary first values, holds by conversion. `}
def forward_patch_first_law
  : eq (FamMap ForwardPatchFamily (boundary_family FibrancyFamily))
      (map_compose ForwardPatchFamily (boundary_family ForwardFamily)
         (boundary_family FibrancyFamily) forward_patch_old
         (map_boundary ForwardFamily FibrancyFamily forward_first))
      (map_compose ForwardPatchFamily (boundary_family ForwardFamily)
         (boundary_family FibrancyFamily) forward_patch_new
         (map_boundary ForwardFamily FibrancyFamily forward_first))
  ≔ rfl.

{` Retain all higher actions of the endpoint replacements. At n
additional boundary axes this is the image of the supplied patch
data, not arbitrary incompatible substitutions on all faces. `}
def forward_patch_n (n : Dim)
  : FamMap (boundary_n n ForwardPatchFamily)
      (boundary_n n (boundary_family ForwardFamily))
  ≔ map_n n ForwardPatchFamily (boundary_family ForwardFamily)
      forward_patch_new

def forward_patch_first_n (n : Dim)
  : let G ≔ ForwardPatchFamily in
    let H ≔ boundary_family ForwardFamily in
    let K ≔ boundary_family FibrancyFamily in
    let m ≔ map_boundary ForwardFamily FibrancyFamily forward_first in
    eq (FamMap (boundary_n n G) (boundary_n n K))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (map_n n G H forward_patch_old) (map_n n H K m))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (forward_patch_n n) (map_n n H K m))
  ≔
  let G ≔ ForwardPatchFamily in
  let H ≔ boundary_family ForwardFamily in
  let K ≔ boundary_family FibrancyFamily in
  let m ≔ map_boundary ForwardFamily FibrancyFamily forward_first in
  let D ≔ FamMap (boundary_n n G) (boundary_n n K) in
  let u
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (map_n n G H forward_patch_old) (map_n n H K m) in
  let v ≔ map_n n G K (map_compose G H K forward_patch_old m) in
  let w
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (forward_patch_n n) (map_n n H K m) in
  eq.cat D u v w (eq.inv D v u (map_compose_n n G H K forward_patch_old m))
    (map_compose_n n G H K forward_patch_new m)

def BackwardPatchState : Type ≔ sig (
  r : BoundaryBase BackwardFamily,
  v0 : Code (backward_code_state (r .s0) (r .z0 .fst)),
  v1 : Code (backward_code_state (r .s1) (r .z1 .fst)),
  h0 : CodeObsEq (backward_code_state (r .s0) (r .z0 .fst)) (r .z0 .snd) v0,
  h1 : CodeObsEq (backward_code_state (r .s1) (r .z1 .fst)) (r .z1 .snd) v1 )

def BackwardPatchFamily : Family ≔ (
  base ≔ BackwardPatchState,
  fibre ≔ p ↦ BoundaryFibre BackwardFamily (p .r))

def backward_patch_old
  : FamMap BackwardPatchFamily (boundary_family BackwardFamily)
  ≔ (base ≔ p ↦ p .r, fibre ≔ p z ↦ z)

def backward_patch_base (p : BackwardPatchState)
  : BoundaryBase BackwardFamily
  ≔ (
  s0 ≔ p .r .s0,
  s1 ≔ p .r .s1,
  s2 ≔ p .r .s2,
  z0 ≔ (p .r .z0 .fst, p .v0),
  z1 ≔ (p .r .z1 .fst, p .v1))

def backward_patch_new
  : FamMap BackwardPatchFamily (boundary_family BackwardFamily)
  ≔ (
  base ≔ backward_patch_base,
  fibre ≔ p z ↦ (
    z .fst,
    replace_code_bridge (backward_code_state (p .r .s0) (p .r .z0 .fst))
      (backward_code_state (p .r .s1) (p .r .z1 .fst))
      (rel backward_code_state (p .r .s2) (z .fst)) (p .r .z0 .snd)
      (p .r .z1 .snd) (p .v0) (p .v1) (p .h0) (p .h1) (z .snd)))

{` Equality of the entire first-projection maps, including the
prescribed boundary first values, holds by conversion. `}
def backward_patch_first_law
  : eq (FamMap BackwardPatchFamily (boundary_family FibrancyFamily))
      (map_compose BackwardPatchFamily (boundary_family BackwardFamily)
         (boundary_family FibrancyFamily) backward_patch_old
         (map_boundary BackwardFamily FibrancyFamily backward_first))
      (map_compose BackwardPatchFamily (boundary_family BackwardFamily)
         (boundary_family FibrancyFamily) backward_patch_new
         (map_boundary BackwardFamily FibrancyFamily backward_first))
  ≔ rfl.

{` Retain all higher actions of the endpoint replacements. At n
additional boundary axes this is the image of the supplied patch
data, not arbitrary incompatible substitutions on all faces. `}
def backward_patch_n (n : Dim)
  : FamMap (boundary_n n BackwardPatchFamily)
      (boundary_n n (boundary_family BackwardFamily))
  ≔ map_n n BackwardPatchFamily (boundary_family BackwardFamily)
      backward_patch_new

def backward_patch_first_n (n : Dim)
  : let G ≔ BackwardPatchFamily in
    let H ≔ boundary_family BackwardFamily in
    let K ≔ boundary_family FibrancyFamily in
    let m ≔ map_boundary BackwardFamily FibrancyFamily backward_first in
    eq (FamMap (boundary_n n G) (boundary_n n K))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (map_n n G H backward_patch_old) (map_n n H K m))
      (map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
         (backward_patch_n n) (map_n n H K m))
  ≔
  let G ≔ BackwardPatchFamily in
  let H ≔ boundary_family BackwardFamily in
  let K ≔ boundary_family FibrancyFamily in
  let m ≔ map_boundary BackwardFamily FibrancyFamily backward_first in
  let D ≔ FamMap (boundary_n n G) (boundary_n n K) in
  let u
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (map_n n G H backward_patch_old) (map_n n H K m) in
  let v ≔ map_n n G K (map_compose G H K backward_patch_old m) in
  let w
    ≔ map_compose (boundary_n n G) (boundary_n n H) (boundary_n n K)
        (backward_patch_n n) (map_n n H K m) in
  eq.cat D u v w
    (eq.inv D v u (map_compose_n n G H K backward_patch_old m))
    (map_compose_n n G H K backward_patch_new m)
