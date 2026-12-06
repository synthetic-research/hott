import "../foundations/contraction"
import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "forward_specs"
import "../boundary/compatible_sections"
import "../boundary/hereditary_inhabitance"
import "hereditary_criterion"
import "../boundary/hereditary_assembly"
import "direct_forward"

def ForwardState : Type ≔ sig (
  A : Type,
  B : Type,
  e : Eqv A B,
  Af : isFibrant A )

def ForwardFibre (s : ForwardState) : Type
  ≔ Pair (isFibrant (s .B))
      (FibrancyComparison (s .A) (s .B) (s .e) (s .Af))

def ForwardBoundary : Type ≔ sig (
  s0 : ForwardState,
  s1 : ForwardState,
  s2 : Br ForwardState s0 s1,
  z0 : ForwardFibre s0,
  z1 : ForwardFibre s1 )

def ForwardBoundaryFibre (r : ForwardBoundary) : Type
  ≔ Br ForwardFibre (r .s2) (r .z0) (r .z1)

def bridge_right_spec (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  : SectionSpec
  ≔ forward_right_spec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B)
      (s0 .e) (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af)

def bridge_left_spec (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  : SectionSpec
  ≔ forward_left_spec (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B)
      (s0 .e) (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af)

def bridge_right_section (s0 s1 : ForwardState)
  (s2 : Br ForwardState s0 s1) (z0 : ForwardFibre s0)
  (z1 : ForwardFibre s1) (z2 : Br ForwardFibre s2 z0 z1)
  : CompatibleSection (bridge_right_spec s0 s1 s2)
  ≔ (
  obs ≔ b ↦ (z2 .fst .trr b, z2 .fst .liftr b),
  wit ≔ a ↦ (z2 .snd .trr a, z2 .snd .liftr a))

def bridge_left_section (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  (z0 : ForwardFibre s0) (z1 : ForwardFibre s1)
  (z2 : Br ForwardFibre s2 z0 z1)
  : CompatibleSection (bridge_left_spec s0 s1 s2)
  ≔ (
  obs ≔ b ↦ (z2 .fst .trl b, z2 .fst .liftl b),
  wit ≔ a ↦ (z2 .snd .trl a, z2 .snd .liftl a))

def forward_right (r : ForwardBoundary) : SectionSpec
  ≔ bridge_right_spec (r .s0) (r .s1) (r .s2)

def forward_left (r : ForwardBoundary) : SectionSpec
  ≔ bridge_left_spec (r .s0) (r .s1) (r .s2)

def forward_child_state (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  (b0 : s0 .B) (b1 : s1 .B)
  : ForwardState
  ≔ (
  A ≔ s2 .A (s0 .e .fro b0) (s1 .e .fro b1),
  B ≔ s2 .B b0 b1,
  e ≔
    bridge_equiv (s0 .A) (s1 .A) (s2 .A) (s0 .B) (s1 .B) (s2 .B) (s0 .e)
      (s1 .e) (s2 .e) b0 b1,
  Af ≔ s2 .Af .id (s0 .e .fro b0) (s1 .e .fro b1))

def forward_child_at (s0 s1 : ForwardState) (s2 : Br ForwardState s0 s1)
  (z0 : ForwardFibre s0) (z1 : ForwardFibre s1)
  (z2 : Br ForwardFibre s2 z0 z1) (b0 : s0 .B) (b1 : s1 .B)
  : ForwardFibre (forward_child_state s0 s1 s2 b0 b1)
  ≔ (z2 .fst .id b0 b1, z2 .snd .id b0 b1)

def forward_child (r : ForwardBoundary)
  (b : Pair (r .s0 .B) (b0 ↦ r .s1 .B))
  : ForwardState
  ≔ forward_child_state (r .s0) (r .s1) (r .s2) (b .fst) (b .snd)

{` Only the five projectable longitudinal methods occur at dimension one.
Their higher actions are not extra ordinary projections. `}
def ForwardObservations (r : ForwardBoundary) : Type ≔ sig (
  right : CompatibleSection (forward_right r),
  left : CompatibleSection (forward_left r),
  children : (b : Pair (r .s0 .B) (b0 ↦ r .s1 .B))
             → ForwardFibre (forward_child r b) )

def forward_observations (r : ForwardBoundary) (z : ForwardBoundaryFibre r)
  : ForwardObservations r
  ≔ (
  right ≔ bridge_right_section (r .s0) (r .s1) (r .s2) (r .z0) (r .z1) z,
  left ≔ bridge_left_section (r .s0) (r .s1) (r .s2) (r .z0) (r .z1) z,
  children ≔ b ↦
    forward_child_at (r .s0) (r .s1) (r .s2) (r .z0) (r .z1) z (b .fst)
      (b .snd))

def fill_forward_boundary (r : ForwardBoundary) : ForwardBoundaryFibre r ≔
  let s0 ≔ r .s0 in
  let s1 ≔ r .s1 in
  let s2 ≔ r .s2 in
  let z0 ≔ r .z0 in
  let z1 ≔ r .z1 in
  (direct_forward (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e)
     (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af) (z0 .fst) (z1 .fst)
     (z0 .snd) (z1 .snd),
   direct_forward_lift (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B)
     (s0 .e) (s1 .e) (s2 .e) (s0 .Af) (s1 .Af) (s2 .Af) (z0 .fst) (z1 .fst)
     (z0 .snd) (z1 .snd))

def assemble_forward_observations_fst (r : ForwardBoundary)
  (u : ForwardObservations r)
  : Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst)
  ≔ [
| .trr.1 ↦ b ↦ u .right .obs b .fst
| .trl.1 ↦ b ↦ u .left .obs b .fst
| .liftr.1 ↦ b ↦ u .right .obs b .snd
| .liftl.1 ↦ b ↦ u .left .obs b .snd
| .id.1 ↦ b c ↦ u .children (b, c) .fst
| .trr.p ⤇ b ⤇ sym ((rel fill_forward_boundary r.2) .fst) .trr.1 b.2
| .trl.p ⤇ b ⤇ sym ((rel fill_forward_boundary r.2) .fst) .trl.1 b.2
| .liftr.p ⤇ b ⤇ sym ((rel fill_forward_boundary r.2) .fst) .liftr.1 b.2
| .liftl.p ⤇ b ⤇ sym ((rel fill_forward_boundary r.2) .fst) .liftl.1 b.2
| .id.p ⤇ b c ⤇ sym ((rel fill_forward_boundary r.2) .fst) .id.1 b.2 c.2]

def assemble_forward_observations_snd (r : ForwardBoundary)
  (u : ForwardObservations r)
  : Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af)
      (assemble_forward_observations_fst r u) (r .z0 .snd) (r .z1 .snd)
  ≔ [
| .trr.1 ↦ a ↦ u .right .wit a .fst
| .trl.1 ↦ a ↦ u .left .wit a .fst
| .liftr.1 ↦ a ↦ u .right .wit a .snd
| .liftl.1 ↦ a ↦ u .left .wit a .snd
| .id.1 ↦ b c ↦ u .children (b, c) .snd
| .trr.p ⤇ a ⤇ sym ((rel fill_forward_boundary r.2) .snd) .trr.1 a.2
| .trl.p ⤇ a ⤇ sym ((rel fill_forward_boundary r.2) .snd) .trl.1 a.2
| .liftr.p ⤇ a ⤇ sym ((rel fill_forward_boundary r.2) .snd) .liftr.1 a.2
| .liftl.p ⤇ a ⤇ sym ((rel fill_forward_boundary r.2) .snd) .liftl.1 a.2
| .id.p ⤇ b c ⤇ sym ((rel fill_forward_boundary r.2) .snd) .id.1 b.2 c.2]

def assemble_forward_observations (r : ForwardBoundary)
  (u : ForwardObservations r)
  : ForwardBoundaryFibre r
  ≔ (
  assemble_forward_observations_fst r u,
  assemble_forward_observations_snd r u)

def forward_observations_assemble (r : ForwardBoundary)
  (u : ForwardObservations r)
  : eq (ForwardObservations r)
      (forward_observations r (assemble_forward_observations r u)) u
  ≔ rfl.

{` The two nonrecursive packages are hereditarily inhabited.  The only
remaining input to this one-step assembly is Hereditary of every child. `}
def ForwardChildInput (r : ForwardBoundary) : Type
  ≔ Pair (r .s0 .B) (b0 ↦ r .s1 .B)

def ForwardChildFamily (r : ForwardBoundary) (b : ForwardChildInput r)
  : Type
  ≔ ForwardFibre (forward_child r b)

def ForwardObservationProduct (r : ForwardBoundary) : Type
  ≔ Pair (CompatibleSection (forward_right r))
      (x ↦
       Pair (CompatibleSection (forward_left r))
         (y ↦ Pi (ForwardChildInput r) (ForwardChildFamily r)))

def forward_observation_product_eqv (r : ForwardBoundary)
  : Eqv (ForwardObservationProduct r) (ForwardObservations r)
  ≔ (
  to ≔ u ↦ (right ≔ u .fst, left ≔ u .snd .fst, children ≔ u .snd .snd),
  fro ≔ v ↦ (v .right, (v .left, v .children)),
  fro_to ≔ u ↦ rfl.,
  to_fro ≔ v ↦ rfl.,
  to_fro_to ≔ u ↦ rfl.)

def hereditary_forward_observations (r : ForwardBoundary)
  (c : (b : ForwardChildInput r) → Hereditary (ForwardChildFamily r b))
  : Hereditary (ForwardObservations r)
  ≔ hereditary_transfer (ForwardObservationProduct r)
      (ForwardObservations r) (forward_observation_product_eqv r)
      (hereditary_sigma (CompatibleSection (forward_right r))
         (x ↦
          Pair (CompatibleSection (forward_left r))
            (y ↦ Pi (ForwardChildInput r) (ForwardChildFamily r)))
         (hereditary_compatible_section (forward_right r))
         (x ↦
          hereditary_sigma (CompatibleSection (forward_left r))
            (y ↦ Pi (ForwardChildInput r) (ForwardChildFamily r))
            (hereditary_compatible_section (forward_left r))
            (y ↦
             hereditary_pi (ForwardChildInput r) (ForwardChildFamily r) c)))
