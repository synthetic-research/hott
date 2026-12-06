import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../obstructions/root_eta"
import "../obstructions/observation_reflection"
import "forward"
import "backward"
import "eta_assembly"
import "endpoint_replacement"
import "comparison_tower"
import "unital_successor"

{` An outer left inverse is sufficient for reflection, and a
reflector upgrades the right inverse of a split observer to a
left inverse. No equality of functions is asserted. `}
def reflect_from_left_inverse (X Y : Type) (f : X → Y) (g : Y → X)
  (h : (x : X) → eq X (g (f x)) x) (x y : X) (p : eq Y (f x) (f y))
  : eq X x y
  ≔ eq.cat X x (g (f y)) y
      (eq.cat X x (g (f x)) (g (f y)) (eq.inv X (g (f x)) x (h x))
         (outer.ap Y X g (f x) (f y) p)) (h y)

def left_inverse_from_reflection (X Y : Type) (f : X → Y) (g : Y → X)
  (k : (y : Y) → eq Y (f (g y)) y)
  (h : (x y : X) → eq Y (f x) (f y) → eq X x y) (x : X)
  : eq X (g (f x)) x
  ≔ h (g (f x)) x (k (f x))

{` A self-patch outer unit gives a uniform reflector of the ACTUAL
self-patch, not of an observation map that it need not factor through.
Its higher action can therefore be tested using reflect_n. `}
def SelfPatch (G : Family) (P : (s : G .base) → G .fibre s → G .fibre s)
  : FamMap G G
  ≔ (base ≔ s ↦ s, fibre ≔ P)

def self_patch_reflects (G : Family)
  (P : (s : G .base) → G .fibre s → G .fibre s)
  (h : (s : G .base) (w : G .fibre s) → eq (G .fibre s) (P s w) w)
  : FibreReflects G G (SelfPatch G P)
  ≔ s ↦
    reflect_from_left_inverse (G .fibre s) (G .fibre s) (P s) (w ↦ w) (h s)

def self_patch_reflects_n (n : Dim) (G : Family)
  (P : (s : G .base) → G .fibre s → G .fibre s)
  (h : (s : G .base) (w : G .fibre s) → eq (G .fibre s) (P s w) w)
  : FibreReflects (boundary_n n G) (boundary_n n G)
      (map_n n G G (SelfPatch G P))
  ≔ reflect_n n G G (SelfPatch G P) (self_patch_reflects G P h)

{` If a self-patch factors through an observer, a unit of that
patch would also give outer equality reflection of the observer.
It suffices to have an equality of the individual outputs. `}
def factor_reflects_from_unit (X Y : Type) (f : X → Y) (g : Y → X)
  (P : X → X) (k : (x : X) → eq X (g (f x)) (P x))
  (u : (x : X) → eq X (P x) x) (x y : X) (p : eq Y (f x) (f y))
  : eq X x y
  ≔ reflect_from_left_inverse X Y f g
      (z ↦ eq.cat X (g (f z)) (P z) z (k z) (u z)) x y p

{` Internal no-go for a patch that forgets the lost Root observation.
This uses the checked higher collision, not failed conversion. `}
def no_root_factored_unit (P : Edge → Edge) (g : Type → Edge)
  (k : (x : Edge) → eq Edge (g (RootCode x)) (P x))
  (u : (x : Edge) → eq Edge (P x) x)
  : Empty
  ≔ no_root_observation_reflection
      (factor_reflects_from_unit Edge Type RootCode g P k u)

def ForwardObservationFamily : Family ≔ (
  base ≔ ForwardBoundary,
  fibre ≔ ForwardObservations)

def ForwardNativeFamily : Family ≔ (
  base ≔ ForwardBoundary,
  fibre ≔ ForwardBoundaryFibre)

def forward_observer : FamMap ForwardNativeFamily ForwardObservationFamily
  ≔ (base ≔ r ↦ r, fibre ≔ forward_observations)

def forward_reflect_from_eta (h : ForwardObservationEta)
  : FibreReflects ForwardNativeFamily ForwardObservationFamily
      forward_observer
  ≔ r ↦
    reflect_from_left_inverse (ForwardBoundaryFibre r)
      (ForwardObservations r) (forward_observations r)
      (assemble_forward_observations r) (h r)

def forward_eta_from_reflect
  (h : FibreReflects ForwardNativeFamily ForwardObservationFamily
         forward_observer)
  : ForwardObservationEta
  ≔ r ↦
    left_inverse_from_reflection (ForwardBoundaryFibre r)
      (ForwardObservations r) (forward_observations r)
      (assemble_forward_observations r) (forward_observations_assemble r)
      (h r)

def forward_self_patch (r : ForwardBoundary) (w : ForwardBoundaryFibre r)
  : ForwardBoundaryFibre r
  ≔ forward_replace r w (r .z0) (r .z1)

def forward_self_patch_observations (r : ForwardBoundary)
  (w : ForwardBoundaryFibre r)
  : eq (ForwardObservations r)
      (forward_observations r (forward_self_patch r w))
      (forward_observations r w)
  ≔ forward_replace_observations_law r w (r .z0) (r .z1)

{` The actual replacement has exactly the original ordinary observation
package at unchanged endpoints. Hence reflection suffices for its
unit. This does not identify the patch with assemble-observe. `}
def forward_unit_from_reflect
  (h : FibreReflects ForwardNativeFamily ForwardObservationFamily
         forward_observer)
  : ForwardReplacementUnit
  ≔ r w ↦
    h r (forward_self_patch r w) w (forward_self_patch_observations r w)

def forward_unit_from_eta (h : ForwardObservationEta)
  : ForwardReplacementUnit
  ≔ forward_unit_from_reflect (forward_reflect_from_eta h)

def forward_patch_map : FamMap ForwardNativeFamily ForwardNativeFamily
  ≔ SelfPatch ForwardNativeFamily forward_self_patch

def forward_patch_reflects_n (n : Dim) (h : ForwardReplacementUnit)
  : FibreReflects (boundary_n n ForwardNativeFamily)
      (boundary_n n ForwardNativeFamily)
      (map_n n ForwardNativeFamily ForwardNativeFamily forward_patch_map)
  ≔ self_patch_reflects_n n ForwardNativeFamily forward_self_patch h

def BackwardObservationFamily : Family ≔ (
  base ≔ BackwardBoundary,
  fibre ≔ BackwardObservations)

def BackwardNativeFamily : Family ≔ (
  base ≔ BackwardBoundary,
  fibre ≔ BackwardBoundaryFibre)

def backward_observer
  : FamMap BackwardNativeFamily BackwardObservationFamily
  ≔ (base ≔ r ↦ r, fibre ≔ backward_observations)

def backward_reflect_from_eta (h : BackwardObservationEta)
  : FibreReflects BackwardNativeFamily BackwardObservationFamily
      backward_observer
  ≔ r ↦
    reflect_from_left_inverse (BackwardBoundaryFibre r)
      (BackwardObservations r) (backward_observations r)
      (assemble_backward_observations r) (h r)

def backward_eta_from_reflect
  (h : FibreReflects BackwardNativeFamily BackwardObservationFamily
         backward_observer)
  : BackwardObservationEta
  ≔ r ↦
    left_inverse_from_reflection (BackwardBoundaryFibre r)
      (BackwardObservations r) (backward_observations r)
      (assemble_backward_observations r) (backward_observations_assemble r)
      (h r)

def backward_self_patch (r : BackwardBoundary)
  (w : BackwardBoundaryFibre r)
  : BackwardBoundaryFibre r
  ≔ backward_replace r w (r .z0) (r .z1)

def backward_self_patch_observations (r : BackwardBoundary)
  (w : BackwardBoundaryFibre r)
  : eq (BackwardObservations r)
      (backward_observations r (backward_self_patch r w))
      (backward_observations r w)
  ≔ backward_replace_observations_law r w (r .z0) (r .z1)

{` The actual replacement has exactly the original ordinary observation
package at unchanged endpoints. Hence reflection suffices for its
unit. This does not identify the patch with assemble-observe. `}
def backward_unit_from_reflect
  (h : FibreReflects BackwardNativeFamily BackwardObservationFamily
         backward_observer)
  : BackwardReplacementUnit
  ≔ r w ↦
    h r (backward_self_patch r w) w (backward_self_patch_observations r w)

def backward_unit_from_eta (h : BackwardObservationEta)
  : BackwardReplacementUnit
  ≔ backward_unit_from_reflect (backward_reflect_from_eta h)

def backward_patch_map : FamMap BackwardNativeFamily BackwardNativeFamily
  ≔ SelfPatch BackwardNativeFamily backward_self_patch

def backward_patch_reflects_n (n : Dim) (h : BackwardReplacementUnit)
  : FibreReflects (boundary_n n BackwardNativeFamily)
      (boundary_n n BackwardNativeFamily)
      (map_n n BackwardNativeFamily BackwardNativeFamily backward_patch_map)
  ≔ self_patch_reflects_n n BackwardNativeFamily backward_self_patch h

{` This route uses the checked internal successor rather than the
conditional nested observation-eta corecursion. `}
def comparison_bisim_from_observation_etas (h : ForwardObservationEta)
  (k : BackwardObservationEta)
  : ComparisonBisimulation
  ≔ comparison_bisim_from_units (forward_unit_from_eta h)
      (backward_unit_from_eta k)
