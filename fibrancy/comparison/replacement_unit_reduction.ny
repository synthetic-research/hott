import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "backward_specs"
import "identity_comparison"
import "comparison_observations"
import "self_cancellation"
import "fibrancy_endpoint_replacement"
import "endpoint_replacement"
import "forward"
import "backward"
import "unital_successor"

{` Separate two possible failures of the first-component unit. Even
if the actual cancellation codes equal identity as whole native
codes, the replacement using the two identity codes still has to
equal the original native bridge. Neither equality is assumed in
the definitions of the algorithms below. `}
def IdentitySelfComparison (A : Type) (f : isFibrant A) : Type
  ≔ FibrancyComparison A A (id_eqv A) f f

def IdentityComparisonExtensionality : Type
  ≔ (A : Type) (f : isFibrant A) (k : IdentitySelfComparison A f) →
    ComparisonObsEq (IdentityComparisonState A f f) k (comparison_refl A f)
    → eq (IdentitySelfComparison A f) k (comparison_refl A f)

def identity_replace (A0 A1 : Type) (A2 : Br Type A0 A1)
  (f0 : isFibrant A0) (f1 : isFibrant A1) (w : Br isFibrant A2 f0 f1)
  : Br isFibrant A2 f0 f1
  ≔ replace_fibrancy_endpoints A0 A1 A2 f0 f1 f0 f1 (comparison_refl A0 f0)
      (comparison_refl A1 f1) w

def identity_replace_reduce (A0 A1 : Type) (A2 : Br Type A0 A1)
  (f0 : isFibrant A0) (f1 : isFibrant A1)
  (k0 : IdentitySelfComparison A0 f0) (k1 : IdentitySelfComparison A1 f1)
  (h0 : eq (IdentitySelfComparison A0 f0) k0 (comparison_refl A0 f0))
  (h1 : eq (IdentitySelfComparison A1 f1) k1 (comparison_refl A1 f1))
  (w : Br isFibrant A2 f0 f1)
  : eq (Br isFibrant A2 f0 f1)
      (replace_fibrancy_endpoints A0 A1 A2 f0 f1 f0 f1 k0 k1 w)
      (identity_replace A0 A1 A2 f0 f1 w)
  ≔
  let X ≔ IdentitySelfComparison A0 f0 in
  let Y ≔ IdentitySelfComparison A1 f1 in
  let Z ≔ Br isFibrant A2 f0 f1 in
  let i0 ≔ comparison_refl A0 f0 in
  let i1 ≔ comparison_refl A1 f1 in
  let F : X → Y → Z
    ≔ a b ↦ replace_fibrancy_endpoints A0 A1 A2 f0 f1 f0 f1 a b w in
  eq.cat Z (F k0 k1) (F i0 k1) (F i0 i1)
    (outer.ap X Z (a ↦ F a k1) k0 i0 h0) (outer.ap Y Z (F i0) k1 i1 h1)

def identity_replace_reversed (A0 A1 : Type) (A2 : Br Type A0 A1)
  (f0 : isFibrant A0) (f1 : isFibrant A1) (w : Br isFibrant A2 f0 f1)
  : Br isFibrant A2 f0 f1
  ≔ replace_fibrancy_endpoints_reversed A0 A1 A2 f0 f1 f0 f1
      (comparison_refl A0 f0) (comparison_refl A1 f1) w

def identity_replace_reduce_reversed (A0 A1 : Type) (A2 : Br Type A0 A1)
  (f0 : isFibrant A0) (f1 : isFibrant A1)
  (k0 : IdentitySelfComparison A0 f0) (k1 : IdentitySelfComparison A1 f1)
  (h0 : eq (IdentitySelfComparison A0 f0) k0 (comparison_refl A0 f0))
  (h1 : eq (IdentitySelfComparison A1 f1) k1 (comparison_refl A1 f1))
  (w : Br isFibrant A2 f0 f1)
  : eq (Br isFibrant A2 f0 f1)
      (replace_fibrancy_endpoints_reversed A0 A1 A2 f0 f1 f0 f1 k0 k1 w)
      (identity_replace_reversed A0 A1 A2 f0 f1 w)
  ≔
  let X ≔ IdentitySelfComparison A0 f0 in
  let Y ≔ IdentitySelfComparison A1 f1 in
  let Z ≔ Br isFibrant A2 f0 f1 in
  let i0 ≔ comparison_refl A0 f0 in
  let i1 ≔ comparison_refl A1 f1 in
  let F : X → Y → Z
    ≔ a b ↦ replace_fibrancy_endpoints_reversed A0 A1 A2 f0 f1 f0 f1 a b w
    in
  eq.cat Z (F k0 k1) (F i0 k1) (F i0 i1)
    (outer.ap X Z (a ↦ F a k1) k0 i0 h0) (outer.ap Y Z (F i0) k1 i1 h1)

{` A native bridge-level forwarding law. It is not the judgmental
codata eta rejected by negative_fibrancy_eta. The two orientations
are kept separate rather than identifying their recursive terms. `}
def IdentityReplacementUnit : Type
  ≔ (A0 A1 : Type) (A2 : Br Type A0 A1) (f0 : isFibrant A0)
    (f1 : isFibrant A1) (w : Br isFibrant A2 f0 f1)
    → eq (Br isFibrant A2 f0 f1) (identity_replace A0 A1 A2 f0 f1 w) w

def IdentityReplacementUnitReversed : Type
  ≔ (A0 A1 : Type) (A2 : Br Type A0 A1) (f0 : isFibrant A0)
    (f1 : isFibrant A1) (w : Br isFibrant A2 f0 f1)
    → eq (Br isFibrant A2 f0 f1)
        (identity_replace_reversed A0 A1 A2 f0 f1 w) w

{` Generic dependent pair path construction, including the code
transport along the chosen first-component path. `}
def unit_pair_path (X : Type) (P : X → Type) (u v : Pair X P)
  (p : eq X (u .fst) (v .fst))
  (q : eqd X P (u .fst) (v .fst) p (u .snd) (v .snd))
  : eq (Pair X P) u v
  ≔ pair_decode X P u v p q

def ForwardUnitFirst (r : ForwardBoundary) : Type
  ≔ Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst)

def ForwardUnitCode (r : ForwardBoundary) (x : ForwardUnitFirst r) : Type
  ≔ Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af) x
      (r .z0 .snd) (r .z1 .snd)

def ForwardFirstUnit : Type
  ≔ (r : ForwardBoundary) (w : ForwardBoundaryFibre r)
    → eq (ForwardUnitFirst r) (forward_replace_first r w (r .z0) (r .z1))
        (w .fst)

def forward_first_unit_from_full (h : ForwardReplacementUnit)
  : ForwardFirstUnit
  ≔ r w ↦
    outer.ap (ForwardBoundaryFibre r) (ForwardUnitFirst r) (z ↦ z .fst)
      (forward_replace r w (r .z0) (r .z1)) w (h r w)

def forward_first_unit_reduce (h : IdentityComparisonExtensionality)
  (u : IdentityReplacementUnit)
  : ForwardFirstUnit
  ≔ r w ↦
  let A0 ≔ r .s0 .B in
  let A1 ≔ r .s1 .B in
  let A2 ≔ r .s2 .B in
  let f0 ≔ r .z0 .fst in
  let f1 ≔ r .z1 .fst in
  let k0 ≔ forward_cancel_at (r .s0) (r .z0) (r .z0) in
  let k1 ≔ forward_cancel_at (r .s1) (r .z1) (r .z1) in
  eq.cat (ForwardUnitFirst r) (forward_replace_first r w (r .z0) (r .z1))
    (identity_replace A0 A1 A2 f0 f1 (w .fst)) (w .fst)
    (identity_replace_reduce A0 A1 A2 f0 f1 k0 k1
       (h A0 f0 k0
          (common_source_self_obs (r .s0 .A) (r .s0 .B) (r .s0 .e)
             (r .s0 .Af) (r .z0 .fst) (r .z0 .snd)))
       (h A1 f1 k1
          (common_source_self_obs (r .s1 .A) (r .s1 .B) (r .s1 .e)
             (r .s1 .Af) (r .z1 .fst) (r .z1 .snd))) (w .fst))
    (u A0 A1 A2 f0 f1 (w .fst))

{` The dependent unit must use the actual first-component equality;
a comparison of codes at separately chosen first values is not enough. `}
def ForwardCodeUnit (p : ForwardFirstUnit) : Type
  ≔ (r : ForwardBoundary) (w : ForwardBoundaryFibre r)
    → eqd (ForwardUnitFirst r) (ForwardUnitCode r)
        (forward_replace_first r w (r .z0) (r .z1)) (w .fst) (p r w)
        (forward_replace_comparison r w (r .z0) (r .z1)) (w .snd)

def forward_full_unit_from_parts (p : ForwardFirstUnit)
  (q : ForwardCodeUnit p)
  : ForwardReplacementUnit
  ≔ r w ↦
  let X ≔ ForwardUnitFirst r in
  let P ≔ ForwardUnitCode r in
  let D ≔ Pair X P in
  let E ≔ ForwardBoundaryFibre r in
  let u : D ≔ (
    forward_replace_first r w (r .z0) (r .z1),
    forward_replace_comparison r w (r .z0) (r .z1)) in
  let v : D ≔ (w .fst, w .snd) in
  let pack : D → E ≔ z ↦ (z .fst, z .snd) in
  outer.ap D E pack u v (unit_pair_path X P u v (p r w) (q r w))

def BackwardUnitFirst (r : BackwardBoundary) : Type
  ≔ Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst)

def BackwardUnitCode (r : BackwardBoundary) (x : BackwardUnitFirst r)
  : Type
  ≔ Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e) x (r .s2 .Bf)
      (r .z0 .snd) (r .z1 .snd)

def BackwardFirstUnit : Type
  ≔ (r : BackwardBoundary) (w : BackwardBoundaryFibre r)
    → eq (BackwardUnitFirst r) (backward_replace_first r w (r .z0) (r .z1))
        (w .fst)

def backward_first_unit_from_full (h : BackwardReplacementUnit)
  : BackwardFirstUnit
  ≔ r w ↦
    outer.ap (BackwardBoundaryFibre r) (BackwardUnitFirst r) (z ↦ z .fst)
      (backward_replace r w (r .z0) (r .z1)) w (h r w)

def backward_first_unit_reduce (h : IdentityComparisonExtensionality)
  (u : IdentityReplacementUnitReversed)
  : BackwardFirstUnit
  ≔ r w ↦
  let A0 ≔ r .s0 .A in
  let A1 ≔ r .s1 .A in
  let A2 ≔ r .s2 .A in
  let f0 ≔ r .z0 .fst in
  let f1 ≔ r .z1 .fst in
  let k0 ≔ backward_cancel_at (r .s0) (r .z0) (r .z0) in
  let k1 ≔ backward_cancel_at (r .s1) (r .z1) (r .z1) in
  eq.cat (BackwardUnitFirst r) (backward_replace_first r w (r .z0) (r .z1))
    (identity_replace_reversed A0 A1 A2 f0 f1 (w .fst)) (w .fst)
    (identity_replace_reduce_reversed A0 A1 A2 f0 f1 k0 k1
       (h A0 f0 k0
          (common_target_self_obs (r .s0 .A) (r .s0 .B) (r .s0 .e)
             (r .z0 .fst) (r .s0 .Bf) (r .z0 .snd)))
       (h A1 f1 k1
          (common_target_self_obs (r .s1 .A) (r .s1 .B) (r .s1 .e)
             (r .z1 .fst) (r .s1 .Bf) (r .z1 .snd))) (w .fst))
    (u A0 A1 A2 f0 f1 (w .fst))

{` The dependent unit must use the actual first-component equality;
a comparison of codes at separately chosen first values is not enough. `}
def BackwardCodeUnit (p : BackwardFirstUnit) : Type
  ≔ (r : BackwardBoundary) (w : BackwardBoundaryFibre r)
    → eqd (BackwardUnitFirst r) (BackwardUnitCode r)
        (backward_replace_first r w (r .z0) (r .z1)) (w .fst) (p r w)
        (backward_replace_comparison r w (r .z0) (r .z1)) (w .snd)

def backward_full_unit_from_parts (p : BackwardFirstUnit)
  (q : BackwardCodeUnit p)
  : BackwardReplacementUnit
  ≔ r w ↦
  let X ≔ BackwardUnitFirst r in
  let P ≔ BackwardUnitCode r in
  let D ≔ Pair X P in
  let E ≔ BackwardBoundaryFibre r in
  let u : D ≔ (
    backward_replace_first r w (r .z0) (r .z1),
    backward_replace_comparison r w (r .z0) (r .z1)) in
  let v : D ≔ (w .fst, w .snd) in
  let pack : D → E ≔ z ↦ (z .fst, z .snd) in
  outer.ap D E pack u v (unit_pair_path X P u v (p r w) (q r w))

