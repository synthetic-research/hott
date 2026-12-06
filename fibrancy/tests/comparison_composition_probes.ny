import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../comparison/backward_specs"
import "../comparison/identity_comparison"
import "../comparison/comparison_composition"
import "../comparison/forward"
import "../comparison/backward"
import "../comparison/comparison_tower"
import "../comparison/comparison_decomposition"
import "../comparison/identity_action_tower"

{` Unit laws for the complete local proof pair, rather than equality
of the higher codata object. The endpoints are generalised before
eliminating the two outer equality proofs. `}
def pair_code_right_unit (X : Type) (P : X → Type) (a b : X) (u : P a)
  (v : P b) (p : eq X a b) (q : eqd X P a b p u v)
  : eq (PairCode X P (a, u) (b, v))
      (pair_code_cat X P (a, u) (b, v) (b, v) (p, q) (rfl., rfl.)) (p, q)
  ≔ match p, q [ rfl., rfl. ↦ rfl. ]

def pair_code_left_unit (X : Type) (P : X → Type) (a b : X) (u : P a)
  (v : P b) (p : eq X a b) (q : eqd X P a b p u v)
  : eq (PairCode X P (a, u) (b, v))
      (pair_code_cat X P (a, u) (a, u) (b, v) (rfl., rfl.) (p, q)) (p, q)
  ≔ match p, q [ rfl., rfl. ↦ rfl. ]

{` The identity comparison can relate a full method-forwarding copy
without asserting outer equality or an outer codata eta principle. `}
def copy_fibrancy (A : Type) (x : isFibrant A) : isFibrant A ≔ [
| .trr.p ↦ x.2 .trr
| .trl.p ↦ x.2 .trl
| .liftr.p ↦ x.2 .liftr
| .liftl.p ↦ x.2 .liftl
| .id.p ↦ x.2 .id]

def copy_compare (A : Type) (x : isFibrant A)
  : FibrancyComparison A A (id_eqv A) x (copy_fibrancy A x)
  ≔ [
| .trr.p ↦ a ↦ rfl.
| .trl.p ↦ a ↦ rfl.
| .liftr.p ↦ a ↦ rfl.
| .liftl.p ↦ a ↦ rfl.
| .id.p ↦ a b ↦ comparison_refl (A.2 a b) (x.2 .id a b)]

def forward_copy_comparison (s : ForwardState) (z : ForwardFibre s)
  : FibrancyComparison (s .A) (s .B) (s .e) (s .Af)
      (copy_fibrancy (s .B) (z .fst))
  ≔ comparison_postcompose (s .A) (s .B) (s .e) (s .Af) (z .fst)
      (copy_fibrancy (s .B) (z .fst)) (z .snd)
      (copy_compare (s .B) (z .fst))

{` The tower action operates on the actual full relative witness.
These conversions have arbitrary prescribed input boundary codes. `}
def forward_action_bridge_first (r : BoundaryBase ForwardActionFamily)
  (z : BoundaryFibre ForwardActionFamily r)
  : eq (Br isFibrant (r .s2 .state .B) (r .s0 .new) (r .s1 .new))
      (forward_action_n (suc. zero.) .fibre r z .fst) (r .s2 .new)
  ≔ rfl.

def backward_action_bridge_first (r : BoundaryBase BackwardActionFamily)
  (z : BoundaryFibre BackwardActionFamily r)
  : eq (Br isFibrant (r .s2 .state .A) (r .s0 .new) (r .s1 .new))
      (backward_action_n (suc. zero.) .fibre r z .fst) (r .s2 .new)
  ≔ rfl.

{` Local proof-unit laws on actual nondegenerate comparison bridges. `}
def post_right_unit (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1) (a : A0)
  : eq
      (PairCode B1 (y ↦ B2 (e0 .to a) y)
         (e1 .to (Af2 .trr a), e2 .to (Af2 .liftr a))
         (Bf2 .trr (e0 .to a), Bf2 .liftr (e0 .to a)))
      (post_right A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 Bf2 Bf0
         Bf1 Bf2 w0 w1 w2 (comparison_refl B0 Bf0) (comparison_refl B1 Bf1)
         (rel comparison_refl B2 Bf2) a) (w2 .trr a, w2 .liftr a)
  ≔ pair_code_right_unit B1 (y ↦ B2 (e0 .to a) y) (e1 .to (Af2 .trr a))
      (Bf2 .trr (e0 .to a)) (e2 .to (Af2 .liftr a)) (Bf2 .liftr (e0 .to a))
      (w2 .trr a) (w2 .liftr a)

def post_left_unit (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1) (a : A1)
  : eq
      (PairCode B0 (y ↦ B2 y (e1 .to a))
         (e0 .to (Af2 .trl a), e2 .to (Af2 .liftl a))
         (Bf2 .trl (e1 .to a), Bf2 .liftl (e1 .to a)))
      (post_left A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 Bf2 Bf0 Bf1
         Bf2 w0 w1 w2 (comparison_refl B0 Bf0) (comparison_refl B1 Bf1)
         (rel comparison_refl B2 Bf2) a) (w2 .trl a, w2 .liftl a)
  ≔ pair_code_right_unit B0 (y ↦ B2 y (e1 .to a)) (e0 .to (Af2 .trl a))
      (Bf2 .trl (e1 .to a)) (e2 .to (Af2 .liftl a)) (Bf2 .liftl (e1 .to a))
      (w2 .trl a) (w2 .liftl a)

