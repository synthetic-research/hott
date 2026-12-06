import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../obstructions/root_eta"
import "../obstructions/observation_injectivity"
import "forward"
import "backward"
import "eta_assembly"
import "endpoint_replacement"
import "comparison_tower"
import "observation_families"
import "unital_successor"

{` An outer left inverse is sufficient for injectivity, and
injectivity upgrades the right inverse of a split observer to a
left inverse. No equality of functions is asserted. `}
def injective_from_left_inverse (X Y : Type) (f : X → Y) (g : Y → X)
  (h : (x : X) → eq X (g (f x)) x) (x y : X) (p : eq Y (f x) (f y))
  : eq X x y
  ≔ eq.cat X x (g (f y)) y
      (eq.cat X x (g (f x)) (g (f y)) (eq.inv X (g (f x)) x (h x))
         (outer.ap Y X g (f x) (f y) p)) (h y)

def left_inverse_from_injective (X Y : Type) (f : X → Y) (g : Y → X)
  (k : (y : Y) → eq Y (f (g y)) y)
  (h : (x y : X) → eq Y (f x) (f y) → eq X x y) (x : X)
  : eq X (g (f x)) x
  ≔ h (g (f x)) x (k (f x))

{` An outer unit of a self-replacement gives uniform injectivity of the
ACTUAL self-replacement, not of an observation map that it need not factor
through. Its higher action can therefore be tested using
boundary_injective_n. `}
def self_replace_map (G : Family)
  (P : (s : G .base) → G .fibre s → G .fibre s)
  : FamMap G G
  ≔ (base ≔ s ↦ s, fibre ≔ P)

def self_replace_injective (G : Family)
  (P : (s : G .base) → G .fibre s → G .fibre s)
  (h : (s : G .base) (w : G .fibre s) → eq (G .fibre s) (P s w) w)
  : FibrewiseInjective G G (self_replace_map G P)
  ≔ s ↦
    injective_from_left_inverse (G .fibre s) (G .fibre s) (P s) (w ↦ w)
      (h s)

def self_replace_injective_n (n : Dim) (G : Family)
  (P : (s : G .base) → G .fibre s → G .fibre s)
  (h : (s : G .base) (w : G .fibre s) → eq (G .fibre s) (P s w) w)
  : FibrewiseInjective (boundary_n n G) (boundary_n n G)
      (map_n n G G (self_replace_map G P))
  ≔ boundary_injective_n n G G (self_replace_map G P)
      (self_replace_injective G P h)

{` If a self-replacement factors through an observer, a unit of that
self-replacement would also make the observer injective for outer equality.
It suffices to have an equality of the individual outputs. `}
def factor_injective_from_unit (X Y : Type) (f : X → Y) (g : Y → X)
  (P : X → X) (k : (x : X) → eq X (g (f x)) (P x))
  (u : (x : X) → eq X (P x) x) (x y : X) (p : eq Y (f x) (f y))
  : eq X x y
  ≔ injective_from_left_inverse X Y f g
      (z ↦ eq.cat X (g (f z)) (P z) z (k z) (u z)) x y p

{` Internal no-go for a self-replacement that forgets the lost Root
observation.
This uses the checked higher collision, not failed conversion. `}
def no_root_factored_unit (P : Edge → Edge) (g : Type → Edge)
  (k : (x : Edge) → eq Edge (g (RootCode x)) (P x))
  (u : (x : Edge) → eq Edge (P x) x)
  : Empty
  ≔ no_root_observation_injectivity
      (factor_injective_from_unit Edge Type RootCode g P k u)

def ForwardNativeFamily : Family ≔ (
  base ≔ ForwardBoundary,
  fibre ≔ ForwardBoundaryFibre)

def forward_observer : FamMap ForwardNativeFamily ForwardObservationFamily
  ≔ (base ≔ r ↦ r, fibre ≔ forward_observations)

def forward_injective_from_eta (h : ForwardObservationEta)
  : FibrewiseInjective ForwardNativeFamily ForwardObservationFamily
      forward_observer
  ≔ r ↦
    injective_from_left_inverse (ForwardBoundaryFibre r)
      (ForwardObservations r) (forward_observations r)
      (assemble_forward_observations r) (h r)

def forward_eta_from_injective
  (h : FibrewiseInjective ForwardNativeFamily ForwardObservationFamily
         forward_observer)
  : ForwardObservationEta
  ≔ r ↦
    left_inverse_from_injective (ForwardBoundaryFibre r)
      (ForwardObservations r) (forward_observations r)
      (assemble_forward_observations r) (forward_observations_assemble r)
      (h r)

def forward_self_replace (r : ForwardBoundary) (w : ForwardBoundaryFibre r)
  : ForwardBoundaryFibre r
  ≔ forward_replace r w (r .z0) (r .z1)

def forward_self_replace_observations (r : ForwardBoundary)
  (w : ForwardBoundaryFibre r)
  : eq (ForwardObservations r)
      (forward_observations r (forward_self_replace r w))
      (forward_observations r w)
  ≔ forward_replace_observations_law r w (r .z0) (r .z1)

{` The actual replacement has exactly the original ordinary observation
package at unchanged endpoints. Hence injectivity suffices for its
unit. This does not identify the replacement with assemble-observe. `}
def forward_unit_from_injective
  (h : FibrewiseInjective ForwardNativeFamily ForwardObservationFamily
         forward_observer)
  : ForwardReplacementUnit
  ≔ r w ↦
    h r (forward_self_replace r w) w
      (forward_self_replace_observations r w)

def forward_unit_from_eta (h : ForwardObservationEta)
  : ForwardReplacementUnit
  ≔ forward_unit_from_injective (forward_injective_from_eta h)

def forward_self_replace_map
  : FamMap ForwardNativeFamily ForwardNativeFamily
  ≔ self_replace_map ForwardNativeFamily forward_self_replace

def forward_self_replace_injective_n (n : Dim) (h : ForwardReplacementUnit)
  : FibrewiseInjective (boundary_n n ForwardNativeFamily)
      (boundary_n n ForwardNativeFamily)
      (map_n n ForwardNativeFamily ForwardNativeFamily
         forward_self_replace_map)
  ≔ self_replace_injective_n n ForwardNativeFamily forward_self_replace h

def BackwardNativeFamily : Family ≔ (
  base ≔ BackwardBoundary,
  fibre ≔ BackwardBoundaryFibre)

def backward_observer
  : FamMap BackwardNativeFamily BackwardObservationFamily
  ≔ (base ≔ r ↦ r, fibre ≔ backward_observations)

def backward_injective_from_eta (h : BackwardObservationEta)
  : FibrewiseInjective BackwardNativeFamily BackwardObservationFamily
      backward_observer
  ≔ r ↦
    injective_from_left_inverse (BackwardBoundaryFibre r)
      (BackwardObservations r) (backward_observations r)
      (assemble_backward_observations r) (h r)

def backward_eta_from_injective
  (h : FibrewiseInjective BackwardNativeFamily BackwardObservationFamily
         backward_observer)
  : BackwardObservationEta
  ≔ r ↦
    left_inverse_from_injective (BackwardBoundaryFibre r)
      (BackwardObservations r) (backward_observations r)
      (assemble_backward_observations r) (backward_observations_assemble r)
      (h r)

def backward_self_replace (r : BackwardBoundary)
  (w : BackwardBoundaryFibre r)
  : BackwardBoundaryFibre r
  ≔ backward_replace r w (r .z0) (r .z1)

def backward_self_replace_observations (r : BackwardBoundary)
  (w : BackwardBoundaryFibre r)
  : eq (BackwardObservations r)
      (backward_observations r (backward_self_replace r w))
      (backward_observations r w)
  ≔ backward_replace_observations_law r w (r .z0) (r .z1)

{` The actual replacement has exactly the original ordinary observation
package at unchanged endpoints. Hence injectivity suffices for its
unit. This does not identify the replacement with assemble-observe. `}
def backward_unit_from_injective
  (h : FibrewiseInjective BackwardNativeFamily BackwardObservationFamily
         backward_observer)
  : BackwardReplacementUnit
  ≔ r w ↦
    h r (backward_self_replace r w) w
      (backward_self_replace_observations r w)

def backward_unit_from_eta (h : BackwardObservationEta)
  : BackwardReplacementUnit
  ≔ backward_unit_from_injective (backward_injective_from_eta h)

def backward_self_replace_map
  : FamMap BackwardNativeFamily BackwardNativeFamily
  ≔ self_replace_map BackwardNativeFamily backward_self_replace

def backward_self_replace_injective_n (n : Dim)
  (h : BackwardReplacementUnit)
  : FibrewiseInjective (boundary_n n BackwardNativeFamily)
      (boundary_n n BackwardNativeFamily)
      (map_n n BackwardNativeFamily BackwardNativeFamily
         backward_self_replace_map)
  ≔ self_replace_injective_n n BackwardNativeFamily backward_self_replace h

{` This route uses the checked internal successor rather than the
conditional nested observation-eta corecursion. `}
def comparison_bisim_from_observation_etas (h : ForwardObservationEta)
  (k : BackwardObservationEta)
  : ComparisonBisimulation
  ≔ comparison_bisim_from_units (forward_unit_from_eta h)
      (backward_unit_from_eta k)
