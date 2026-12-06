import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "backward_specs"
import "identity_comparison"
import "comparison_endpoint_replacement"
import "fibrancy_endpoint_replacement"
import "forward"
import "backward"

{` The old and new endpoints lie over exactly the same mathematical
states. The relative first bridge is chosen, not given. `}
def forward_replace_state (r : ForwardBoundary) (v0 : ForwardFibre (r .s0))
  (v1 : ForwardFibre (r .s1))
  : ForwardBoundary
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ v0, z1 ≔ v1)

def forward_cancel_at (s : ForwardState) (u v : ForwardFibre s)
  : FibrancyComparison (s .B) (s .B) (id_eqv (s .B)) (u .fst) (v .fst)
  ≔ comparison_common_source (s .A) (s .B) (s .e) (s .Af) (u .fst) (v .fst)
      (u .snd) (v .snd)

def forward_replace_first (r : ForwardBoundary)
  (w : ForwardBoundaryFibre r) (v0 : ForwardFibre (r .s0))
  (v1 : ForwardFibre (r .s1))
  : Br isFibrant (r .s2 .B) (v0 .fst) (v1 .fst)
  ≔ replace_fibrancy_endpoints (r .s0 .B) (r .s1 .B) (r .s2 .B)
      (r .z0 .fst) (r .z1 .fst) (v0 .fst) (v1 .fst)
      (forward_cancel_at (r .s0) (r .z0) v0)
      (forward_cancel_at (r .s1) (r .z1) v1) (w .fst)

def forward_replace_identity (r : ForwardBoundary)
  (w : ForwardBoundaryFibre r) (v0 : ForwardFibre (r .s0))
  (v1 : ForwardFibre (r .s1))
  : Br FibrancyComparison (r .s2 .B) (r .s2 .B) (rel id_eqv (r .s2 .B))
      (w .fst) (forward_replace_first r w v0 v1)
      (forward_cancel_at (r .s0) (r .z0) v0)
      (forward_cancel_at (r .s1) (r .z1) v1)
  ≔ replace_fibrancy_endpoints_code (r .s0 .B) (r .s1 .B) (r .s2 .B)
      (r .z0 .fst) (r .z1 .fst) (v0 .fst) (v1 .fst)
      (forward_cancel_at (r .s0) (r .z0) v0)
      (forward_cancel_at (r .s1) (r .z1) v1) (w .fst)

def forward_replace_composed (r : ForwardBoundary)
  (w : ForwardBoundaryFibre r) (v0 : ForwardFibre (r .s0))
  (v1 : ForwardFibre (r .s1))
  : ForwardBoundaryFibre (forward_replace_state r v0 v1)
  ≔ (
  forward_replace_first r w v0 v1,
  post_cancel_relative (r .s0 .A) (r .s1 .A) (r .s0 .B) (r .s1 .B)
    (r .s2 .A) (r .s2 .B) (r .s0 .e) (r .s1 .e) (r .s2 .e) (r .s0 .Af)
    (r .s1 .Af) (r .s2 .Af) (r .z0 .fst) (r .z1 .fst) (w .fst) (v0 .fst)
    (v1 .fst) (forward_replace_first r w v0 v1) (r .z0 .snd) (r .z1 .snd)
    (w .snd) (v0 .snd) (v1 .snd) (forward_replace_identity r w v0 v1))

def backward_replace_state (r : BackwardBoundary)
  (v0 : BackwardFibre (r .s0)) (v1 : BackwardFibre (r .s1))
  : BackwardBoundary
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ v0, z1 ≔ v1)

def backward_cancel_at (s : BackwardState) (u v : BackwardFibre s)
  : FibrancyComparison (s .A) (s .A) (id_eqv (s .A)) (v .fst) (u .fst)
  ≔ comparison_common_target (s .A) (s .B) (s .e) (v .fst) (u .fst) (s .Bf)
      (v .snd) (u .snd)

def backward_replace_first (r : BackwardBoundary)
  (w : BackwardBoundaryFibre r) (v0 : BackwardFibre (r .s0))
  (v1 : BackwardFibre (r .s1))
  : Br isFibrant (r .s2 .A) (v0 .fst) (v1 .fst)
  ≔ replace_fibrancy_endpoints_reversed (r .s0 .A) (r .s1 .A) (r .s2 .A)
      (r .z0 .fst) (r .z1 .fst) (v0 .fst) (v1 .fst)
      (backward_cancel_at (r .s0) (r .z0) v0)
      (backward_cancel_at (r .s1) (r .z1) v1) (w .fst)

def backward_replace_identity (r : BackwardBoundary)
  (w : BackwardBoundaryFibre r) (v0 : BackwardFibre (r .s0))
  (v1 : BackwardFibre (r .s1))
  : Br FibrancyComparison (r .s2 .A) (r .s2 .A) (rel id_eqv (r .s2 .A))
      (backward_replace_first r w v0 v1) (w .fst)
      (backward_cancel_at (r .s0) (r .z0) v0)
      (backward_cancel_at (r .s1) (r .z1) v1)
  ≔ replace_fibrancy_endpoints_reversed_code (r .s0 .A) (r .s1 .A)
      (r .s2 .A) (r .z0 .fst) (r .z1 .fst) (v0 .fst) (v1 .fst)
      (backward_cancel_at (r .s0) (r .z0) v0)
      (backward_cancel_at (r .s1) (r .z1) v1) (w .fst)

def backward_replace_composed (r : BackwardBoundary)
  (w : BackwardBoundaryFibre r) (v0 : BackwardFibre (r .s0))
  (v1 : BackwardFibre (r .s1))
  : BackwardBoundaryFibre (backward_replace_state r v0 v1)
  ≔ (
  backward_replace_first r w v0 v1,
  pre_cancel_relative (r .s0 .A) (r .s1 .A) (r .s0 .B) (r .s1 .B)
    (r .s2 .A) (r .s2 .B) (r .s0 .e) (r .s1 .e) (r .s2 .e) (v0 .fst)
    (v1 .fst) (backward_replace_first r w v0 v1) (r .z0 .fst) (r .z1 .fst)
    (w .fst) (r .s0 .Bf) (r .s1 .Bf) (r .s2 .Bf) (v0 .snd) (v1 .snd)
    (r .z0 .snd) (r .z1 .snd) (w .snd)
    (backward_replace_identity r w v0 v1))

{` The composed bridge supplies the fresh methods. All existing-axis
methods of the original comparison are still well typed, since the first
bridge retained its five existing-axis methods exactly. `}
def forward_replace_comparison (r : ForwardBoundary)
  (w : ForwardBoundaryFibre r) (v0 : ForwardFibre (r .s0))
  (v1 : ForwardFibre (r .s1))
  : Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af)
      (forward_replace_first r w v0 v1) (v0 .snd) (v1 .snd)
  ≔
  let c ≔ (forward_replace_composed r w v0 v1) .snd in
  [ .trr.1 ↦ w .snd .trr
  | .trl.1 ↦ w .snd .trl
  | .liftr.1 ↦ w .snd .liftr
  | .liftl.1 ↦ w .snd .liftl
  | .id.1 ↦ w .snd .id
  | .trr.p ⤇ a ⤇ sym c.2 .trr.1 a.2
  | .trl.p ⤇ a ⤇ sym c.2 .trl.1 a.2
  | .liftr.p ⤇ a ⤇ sym c.2 .liftr.1 a.2
  | .liftl.p ⤇ a ⤇ sym c.2 .liftl.1 a.2
  | .id.p ⤇ b d ⤇ sym c.2 .id.1 b.2 d.2]

def forward_replace (r : ForwardBoundary) (w : ForwardBoundaryFibre r)
  (v0 : ForwardFibre (r .s0)) (v1 : ForwardFibre (r .s1))
  : ForwardBoundaryFibre (forward_replace_state r v0 v1)
  ≔ (forward_replace_first r w v0 v1, forward_replace_comparison r w v0 v1)

def backward_replace_comparison (r : BackwardBoundary)
  (w : BackwardBoundaryFibre r) (v0 : BackwardFibre (r .s0))
  (v1 : BackwardFibre (r .s1))
  : Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e)
      (backward_replace_first r w v0 v1) (r .s2 .Bf) (v0 .snd) (v1 .snd)
  ≔
  let c ≔ (backward_replace_composed r w v0 v1) .snd in
  [ .trr.1 ↦ w .snd .trr
  | .trl.1 ↦ w .snd .trl
  | .liftr.1 ↦ w .snd .liftr
  | .liftl.1 ↦ w .snd .liftl
  | .id.1 ↦ w .snd .id
  | .trr.p ⤇ a ⤇ sym c.2 .trr.1 a.2
  | .trl.p ⤇ a ⤇ sym c.2 .trl.1 a.2
  | .liftr.p ⤇ a ⤇ sym c.2 .liftr.1 a.2
  | .liftl.p ⤇ a ⤇ sym c.2 .liftl.1 a.2
  | .id.p ⤇ b d ⤇ sym c.2 .id.1 b.2 d.2]

def backward_replace (r : BackwardBoundary) (w : BackwardBoundaryFibre r)
  (v0 : BackwardFibre (r .s0)) (v1 : BackwardFibre (r .s1))
  : BackwardBoundaryFibre (backward_replace_state r v0 v1)
  ≔ (
  backward_replace_first r w v0 v1,
  backward_replace_comparison r w v0 v1)

{` The nominal observation record types need explicit record adapters, even when
all field types agree. Both full projected packages are retained. `}
def forward_replace_observations (r : ForwardBoundary)
  (v0 : ForwardFibre (r .s0)) (v1 : ForwardFibre (r .s1))
  (u : ForwardObservations r)
  : ForwardObservations (forward_replace_state r v0 v1)
  ≔ (right ≔ u .right, left ≔ u .left, children ≔ u .children)

def forward_replace_observations_law (r : ForwardBoundary)
  (w : ForwardBoundaryFibre r) (v0 : ForwardFibre (r .s0))
  (v1 : ForwardFibre (r .s1))
  : eq (ForwardObservations (forward_replace_state r v0 v1))
      (forward_observations (forward_replace_state r v0 v1)
         (forward_replace r w v0 v1))
      (forward_replace_observations r v0 v1 (forward_observations r w))
  ≔ rfl.

def backward_replace_observations (r : BackwardBoundary)
  (v0 : BackwardFibre (r .s0)) (v1 : BackwardFibre (r .s1))
  (u : BackwardObservations r)
  : BackwardObservations (backward_replace_state r v0 v1)
  ≔ (
  right ≔ u .right,
  left ≔ u .left,
  children ≔ (obs ≔ u .children .obs, wit ≔ u .children .wit))

def backward_replace_observations_law (r : BackwardBoundary)
  (w : BackwardBoundaryFibre r) (v0 : BackwardFibre (r .s0))
  (v1 : BackwardFibre (r .s1))
  : eq (BackwardObservations (backward_replace_state r v0 v1))
      (backward_observations (backward_replace_state r v0 v1)
         (backward_replace r w v0 v1))
      (backward_replace_observations r v0 v1 (backward_observations r w))
  ≔ rfl.
