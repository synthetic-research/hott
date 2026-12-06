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
states. The relative first bridge is chosen, not prescribed. `}
def forward_replace_state (r : RelativeState) (v0 : ForwardFibre (r .s0))
  (v1 : ForwardFibre (r .s1))
  : RelativeState
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ v0, z1 ≔ v1)

def forward_cancel_at (s : ForwardState) (u v : ForwardFibre s)
  : FibIso (s .B) (s .B) (id_eqv (s .B)) (u .fst) (v .fst)
  ≔ fib_common_source (s .A) (s .B) (s .e) (s .Af) (u .fst) (v .fst)
      (u .snd) (v .snd)

def forward_replace_first (r : RelativeState) (w : RelativeFibre r)
  (v0 : ForwardFibre (r .s0)) (v1 : ForwardFibre (r .s1))
  : Br isFibrant (r .s2 .B) (v0 .fst) (v1 .fst)
  ≔ patch_fibrancy (r .s0 .B) (r .s1 .B) (r .s2 .B) (r .z0 .fst)
      (r .z1 .fst) (v0 .fst) (v1 .fst)
      (forward_cancel_at (r .s0) (r .z0) v0)
      (forward_cancel_at (r .s1) (r .z1) v1) (w .fst)

def forward_replace_identity (r : RelativeState) (w : RelativeFibre r)
  (v0 : ForwardFibre (r .s0)) (v1 : ForwardFibre (r .s1))
  : Br FibIso (r .s2 .B) (r .s2 .B) (rel id_eqv (r .s2 .B)) (w .fst)
      (forward_replace_first r w v0 v1)
      (forward_cancel_at (r .s0) (r .z0) v0)
      (forward_cancel_at (r .s1) (r .z1) v1)
  ≔ patch_fibrancy_code (r .s0 .B) (r .s1 .B) (r .s2 .B) (r .z0 .fst)
      (r .z1 .fst) (v0 .fst) (v1 .fst)
      (forward_cancel_at (r .s0) (r .z0) v0)
      (forward_cancel_at (r .s1) (r .z1) v1) (w .fst)

def forward_replace_composed (r : RelativeState) (w : RelativeFibre r)
  (v0 : ForwardFibre (r .s0)) (v1 : ForwardFibre (r .s1))
  : RelativeFibre (forward_replace_state r v0 v1)
  ≔ (
  forward_replace_first r w v0 v1,
  post_cancel_relative (r .s0 .A) (r .s1 .A) (r .s0 .B) (r .s1 .B)
    (r .s2 .A) (r .s2 .B) (r .s0 .e) (r .s1 .e) (r .s2 .e) (r .s0 .Af)
    (r .s1 .Af) (r .s2 .Af) (r .z0 .fst) (r .z1 .fst) (w .fst) (v0 .fst)
    (v1 .fst) (forward_replace_first r w v0 v1) (r .z0 .snd) (r .z1 .snd)
    (w .snd) (v0 .snd) (v1 .snd) (forward_replace_identity r w v0 v1))

def backward_replace_state (r : BackRelativeState) (v0 : BackFibre (r .s0))
  (v1 : BackFibre (r .s1))
  : BackRelativeState
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ v0, z1 ≔ v1)

def backward_cancel_at (s : BackState) (u v : BackFibre s)
  : FibIso (s .A) (s .A) (id_eqv (s .A)) (v .fst) (u .fst)
  ≔ fib_common_target (s .A) (s .B) (s .e) (v .fst) (u .fst) (s .Bf)
      (v .snd) (u .snd)

def backward_replace_first (r : BackRelativeState) (w : BackRelative r)
  (v0 : BackFibre (r .s0)) (v1 : BackFibre (r .s1))
  : Br isFibrant (r .s2 .A) (v0 .fst) (v1 .fst)
  ≔ patch_fibrancy_back (r .s0 .A) (r .s1 .A) (r .s2 .A) (r .z0 .fst)
      (r .z1 .fst) (v0 .fst) (v1 .fst)
      (backward_cancel_at (r .s0) (r .z0) v0)
      (backward_cancel_at (r .s1) (r .z1) v1) (w .fst)

def backward_replace_identity (r : BackRelativeState) (w : BackRelative r)
  (v0 : BackFibre (r .s0)) (v1 : BackFibre (r .s1))
  : Br FibIso (r .s2 .A) (r .s2 .A) (rel id_eqv (r .s2 .A))
      (backward_replace_first r w v0 v1) (w .fst)
      (backward_cancel_at (r .s0) (r .z0) v0)
      (backward_cancel_at (r .s1) (r .z1) v1)
  ≔ patch_fibrancy_back_code (r .s0 .A) (r .s1 .A) (r .s2 .A) (r .z0 .fst)
      (r .z1 .fst) (v0 .fst) (v1 .fst)
      (backward_cancel_at (r .s0) (r .z0) v0)
      (backward_cancel_at (r .s1) (r .z1) v1) (w .fst)

def backward_replace_composed (r : BackRelativeState) (w : BackRelative r)
  (v0 : BackFibre (r .s0)) (v1 : BackFibre (r .s1))
  : BackRelative (backward_replace_state r v0 v1)
  ≔ (
  backward_replace_first r w v0 v1,
  pre_cancel_relative (r .s0 .A) (r .s1 .A) (r .s0 .B) (r .s1 .B)
    (r .s2 .A) (r .s2 .B) (r .s0 .e) (r .s1 .e) (r .s2 .e) (v0 .fst)
    (v1 .fst) (backward_replace_first r w v0 v1) (r .z0 .fst) (r .z1 .fst)
    (w .fst) (r .s0 .Bf) (r .s1 .Bf) (r .s2 .Bf) (v0 .snd) (v1 .snd)
    (r .z0 .snd) (r .z1 .snd) (w .snd)
    (backward_replace_identity r w v0 v1))

{` The composed bridge supplies the fresh methods. All present methods
of the original comparison are still well typed, since the first
bridge retained its five present methods exactly. `}
def forward_replace_code (r : RelativeState) (w : RelativeFibre r)
  (v0 : ForwardFibre (r .s0)) (v1 : ForwardFibre (r .s1))
  : Br FibIso (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af)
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

def forward_replace (r : RelativeState) (w : RelativeFibre r)
  (v0 : ForwardFibre (r .s0)) (v1 : ForwardFibre (r .s1))
  : RelativeFibre (forward_replace_state r v0 v1)
  ≔ (forward_replace_first r w v0 v1, forward_replace_code r w v0 v1)

def backward_replace_code (r : BackRelativeState) (w : BackRelative r)
  (v0 : BackFibre (r .s0)) (v1 : BackFibre (r .s1))
  : Br FibIso (r .s2 .A) (r .s2 .B) (r .s2 .e)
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

def backward_replace (r : BackRelativeState) (w : BackRelative r)
  (v0 : BackFibre (r .s0)) (v1 : BackFibre (r .s1))
  : BackRelative (backward_replace_state r v0 v1)
  ≔ (backward_replace_first r w v0 v1, backward_replace_code r w v0 v1)

{` The nominal Step types need explicit record adapters, even when
all field types agree. Both full projected packages are retained. `}
def forward_step_retarget (r : RelativeState) (v0 : ForwardFibre (r .s0))
  (v1 : ForwardFibre (r .s1)) (u : Step r)
  : Step (forward_replace_state r v0 v1)
  ≔ (lr ≔ u .lr, ll ≔ u .ll, li ≔ u .li)

def forward_replace_step (r : RelativeState) (w : RelativeFibre r)
  (v0 : ForwardFibre (r .s0)) (v1 : ForwardFibre (r .s1))
  : eq (Step (forward_replace_state r v0 v1))
      (encode_step (forward_replace_state r v0 v1)
         (forward_replace r w v0 v1))
      (forward_step_retarget r v0 v1 (encode_step r w))
  ≔ rfl.

def backward_step_retarget (r : BackRelativeState) (v0 : BackFibre (r .s0))
  (v1 : BackFibre (r .s1)) (u : BackStep r)
  : BackStep (backward_replace_state r v0 v1)
  ≔ (
  lr ≔ u .lr,
  ll ≔ u .ll,
  child ≔ (obs ≔ u .child .obs, wit ≔ u .child .wit))

def backward_replace_step (r : BackRelativeState) (w : BackRelative r)
  (v0 : BackFibre (r .s0)) (v1 : BackFibre (r .s1))
  : eq (BackStep (backward_replace_state r v0 v1))
      (encode_back (backward_replace_state r v0 v1)
         (backward_replace r w v0 v1))
      (backward_step_retarget r v0 v1 (encode_back r w))
  ≔ rfl.
