import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "backward_specs"
import "backward_transfer"
import "identity_comparison"

{` Compose complete dependent pair paths, not just transport values. `}
def pair_code_cat (X : Type) (P : X → Type) (u v w : Pair X P)
  (p : PairCode X P u v) (q : PairCode X P v w)
  : PairCode X P u w
  ≔ pair_encode X P u w
      (eq.cat (Pair X P) u v w (pair_decode X P u v (p .fst) (p .snd))
         (pair_decode X P v w (q .fst) (q .snd)))

{` Postcomposition by an identity comparison does not change the
original equivalence, even at the recursive child. `}
def post_right (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1) (Cf0 : isFibrant B0) (Cf1 : isFibrant B1)
  (Cf2 : Br isFibrant B2 Cf0 Cf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1)
  (v0 : FibrancyComparison B0 B0 (id_eqv B0) Bf0 Cf0)
  (v1 : FibrancyComparison B1 B1 (id_eqv B1) Bf1 Cf1)
  (v2 : Br FibrancyComparison B2 B2 (rel id_eqv B2) Bf2 Cf2 v0 v1) (a : A0)
  : PairCode B1 (y ↦ B2 (e0 .to a) y)
      (e1 .to (Af2 .trr a), e2 .to (Af2 .liftr a))
      (Cf2 .trr (e0 .to a), Cf2 .liftr (e0 .to a))
  ≔ pair_code_cat B1 (y ↦ B2 (e0 .to a) y)
      (e1 .to (Af2 .trr a), e2 .to (Af2 .liftr a))
      (Bf2 .trr (e0 .to a), Bf2 .liftr (e0 .to a))
      (Cf2 .trr (e0 .to a), Cf2 .liftr (e0 .to a)) (w2 .trr a, w2 .liftr a)
      (v2 .trr (e0 .to a), v2 .liftr (e0 .to a))

def post_left (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1) (Cf0 : isFibrant B0) (Cf1 : isFibrant B1)
  (Cf2 : Br isFibrant B2 Cf0 Cf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1)
  (v0 : FibrancyComparison B0 B0 (id_eqv B0) Bf0 Cf0)
  (v1 : FibrancyComparison B1 B1 (id_eqv B1) Bf1 Cf1)
  (v2 : Br FibrancyComparison B2 B2 (rel id_eqv B2) Bf2 Cf2 v0 v1) (a : A1)
  : PairCode B0 (y ↦ B2 y (e1 .to a))
      (e0 .to (Af2 .trl a), e2 .to (Af2 .liftl a))
      (Cf2 .trl (e1 .to a), Cf2 .liftl (e1 .to a))
  ≔ pair_code_cat B0 (y ↦ B2 y (e1 .to a))
      (e0 .to (Af2 .trl a), e2 .to (Af2 .liftl a))
      (Bf2 .trl (e1 .to a), Bf2 .liftl (e1 .to a))
      (Cf2 .trl (e1 .to a), Cf2 .liftl (e1 .to a)) (w2 .trl a, w2 .liftl a)
      (v2 .trl (e1 .to a), v2 .liftl (e1 .to a))

def comparison_postcompose (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf Cf : isFibrant B) (w : FibrancyComparison A B e Af Bf)
  (v : FibrancyComparison B B (id_eqv B) Bf Cf)
  : FibrancyComparison A B e Af Cf
  ≔ [
| .trr.p ↦ a ↦
    (post_right A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2 Bf.0
       Bf.1 Bf.2 Cf.0 Cf.1 Cf.2 w.0 w.1 w.2 v.0 v.1 v.2 a) .fst
| .liftr.p ↦ a ↦
    (post_right A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2 Bf.0
       Bf.1 Bf.2 Cf.0 Cf.1 Cf.2 w.0 w.1 w.2 v.0 v.1 v.2 a) .snd
| .trl.p ↦ a ↦
    (post_left A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2 Bf.0 Bf.1
       Bf.2 Cf.0 Cf.1 Cf.2 w.0 w.1 w.2 v.0 v.1 v.2 a) .fst
| .liftl.p ↦ a ↦
    (post_left A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2 Bf.0 Bf.1
       Bf.2 Cf.0 Cf.1 Cf.2 w.0 w.1 w.2 v.0 v.1 v.2 a) .snd
| .id.p ↦ b0 b1 ↦
    comparison_postcompose (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
      (bridge_equiv A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
      (Af.2 .id (e.0 .fro b0) (e.1 .fro b1)) (Bf.2 .id b0 b1)
      (Cf.2 .id b0 b1) (w.2 .id b0 b1) (v.2 .id b0 b1)]

{` Precomposition uses the actual image of the complete source pair.
It transports its outer equality before composing the original code. `}
def pre_right (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Cf0 : isFibrant A0) (Cf1 : isFibrant A1)
  (Cf2 : Br isFibrant A2 Cf0 Cf1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (v0 : FibrancyComparison A0 A0 (id_eqv A0) Af0 Cf0)
  (v1 : FibrancyComparison A1 A1 (id_eqv A1) Af1 Cf1)
  (v2 : Br FibrancyComparison A2 A2 (rel id_eqv A2) Af2 Cf2 v0 v1)
  (w0 : FibrancyComparison A0 B0 e0 Cf0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Cf1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Cf2 Bf2 w0 w1) (a : A0)
  : PairCode B1 (y ↦ B2 (e0 .to a) y)
      (e1 .to (Af2 .trr a), e2 .to (Af2 .liftr a))
      (Bf2 .trr (e0 .to a), Bf2 .liftr (e0 .to a))
  ≔
  let X ≔ Pair A1 (y ↦ A2 a y) in
  let Y ≔ Pair B1 (y ↦ B2 (e0 .to a) y) in
  let f : X → Y ≔ u ↦ (e1 .to (u .fst), e2 .to (u .snd)) in
  let u : X ≔ (Af2 .trr a, Af2 .liftr a) in
  let v : X ≔ (Cf2 .trr a, Cf2 .liftr a) in
  let t : Y ≔ (Bf2 .trr (e0 .to a), Bf2 .liftr (e0 .to a)) in
  pair_code_cat B1 (y ↦ B2 (e0 .to a) y) (f u) (f v) t
    (pair_encode B1 (y ↦ B2 (e0 .to a) y) (f u) (f v)
       (outer.ap X Y f u v
          (pair_decode A1 (y ↦ A2 a y) u v (v2 .trr a) (v2 .liftr a))))
    (w2 .trr a, w2 .liftr a)

def pre_left (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Cf0 : isFibrant A0) (Cf1 : isFibrant A1) (Cf2 : Br isFibrant A2 Cf0 Cf1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1) (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (v0 : FibrancyComparison A0 A0 (id_eqv A0) Af0 Cf0)
  (v1 : FibrancyComparison A1 A1 (id_eqv A1) Af1 Cf1)
  (v2 : Br FibrancyComparison A2 A2 (rel id_eqv A2) Af2 Cf2 v0 v1)
  (w0 : FibrancyComparison A0 B0 e0 Cf0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Cf1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Cf2 Bf2 w0 w1) (a : A1)
  : PairCode B0 (y ↦ B2 y (e1 .to a))
      (e0 .to (Af2 .trl a), e2 .to (Af2 .liftl a))
      (Bf2 .trl (e1 .to a), Bf2 .liftl (e1 .to a))
  ≔
  let X ≔ Pair A0 (y ↦ A2 y a) in
  let Y ≔ Pair B0 (y ↦ B2 y (e1 .to a)) in
  let f : X → Y ≔ u ↦ (e0 .to (u .fst), e2 .to (u .snd)) in
  let u : X ≔ (Af2 .trl a, Af2 .liftl a) in
  let v : X ≔ (Cf2 .trl a, Cf2 .liftl a) in
  let t : Y ≔ (Bf2 .trl (e1 .to a), Bf2 .liftl (e1 .to a)) in
  pair_code_cat B0 (y ↦ B2 y (e1 .to a)) (f u) (f v) t
    (pair_encode B0 (y ↦ B2 y (e1 .to a)) (f u) (f v)
       (outer.ap X Y f u v
          (pair_decode A0 (y ↦ A2 y a) u v (v2 .trl a) (v2 .liftl a))))
    (w2 .trl a, w2 .liftl a)

def comparison_precompose (A B : Type) (e : Eqv A B) (Af Cf : isFibrant A)
  (Bf : isFibrant B) (v : FibrancyComparison A A (id_eqv A) Af Cf)
  (w : FibrancyComparison A B e Cf Bf)
  : FibrancyComparison A B e Af Bf
  ≔ [
| .trr.p ↦ a ↦
    (pre_right A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2 Cf.0 Cf.1
       Cf.2 Bf.0 Bf.1 Bf.2 v.0 v.1 v.2 w.0 w.1 w.2 a) .fst
| .liftr.p ↦ a ↦
    (pre_right A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2 Cf.0 Cf.1
       Cf.2 Bf.0 Bf.1 Bf.2 v.0 v.1 v.2 w.0 w.1 w.2 a) .snd
| .trl.p ↦ a ↦
    (pre_left A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2 Cf.0 Cf.1
       Cf.2 Bf.0 Bf.1 Bf.2 v.0 v.1 v.2 w.0 w.1 w.2 a) .fst
| .liftl.p ↦ a ↦
    (pre_left A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2 Cf.0 Cf.1
       Cf.2 Bf.0 Bf.1 Bf.2 v.0 v.1 v.2 w.0 w.1 w.2 a) .snd
| .id.p ↦ b0 b1 ↦
    comparison_precompose (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
      (bridge_equiv A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
      (Af.2 .id (e.0 .fro b0) (e.1 .fro b1))
      (Cf.2 .id (e.0 .fro b0) (e.1 .fro b1)) (Bf.2 .id b0 b1)
      (v.2 .id (e.0 .fro b0) (e.1 .fro b1)) (w.2 .id b0 b1)]

{` A common source can be cancelled without outer equality of codata.
Conversely, rebase across the actual identity comparison. `}
def identity_comparison_inverse (A : Type) (f g : isFibrant A)
  (w : FibrancyComparison A A (id_eqv A) f g)
  : FibrancyComparison A A (id_eqv A) g f
  ≔ comparison_common_source A A (id_eqv A) f g f w (comparison_refl A f)

def identity_comparison_compose (A : Type) (f g h : isFibrant A)
  (u : FibrancyComparison A A (id_eqv A) f g)
  (v : FibrancyComparison A A (id_eqv A) g h)
  : FibrancyComparison A A (id_eqv A) f h
  ≔ comparison_postcompose A A (id_eqv A) f g h u v

{` Compare against the canonical transfer without changing the original
first component. These maps are not claimed inverse as codata values. `}
def forward_identity (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf)
  : FibrancyComparison B B (id_eqv B) (forward_transfer A B e Af) Bf
  ≔ comparison_common_source A B e Af (forward_transfer A B e Af) Bf
      (forward_comparison A B e Af) w

def forward_from_identity (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B)
  (w : FibrancyComparison B B (id_eqv B) (forward_transfer A B e Af) Bf)
  : FibrancyComparison A B e Af Bf
  ≔ comparison_postcompose A B e Af (forward_transfer A B e Af) Bf
      (forward_comparison A B e Af) w

def backward_identity (A B : Type) (e : Eqv A B) (Bf : isFibrant B)
  (Af : isFibrant A) (w : FibrancyComparison A B e Af Bf)
  : FibrancyComparison A A (id_eqv A) Af (backward_transfer A B e Bf)
  ≔ comparison_common_target A B e Af (backward_transfer A B e Bf) Bf w
      (backward_comparison A B e Bf)

def backward_from_identity (A B : Type) (e : Eqv A B) (Bf : isFibrant B)
  (Af : isFibrant A)
  (w : FibrancyComparison A A (id_eqv A) Af (backward_transfer A B e Bf))
  : FibrancyComparison A B e Af Bf
  ≔ comparison_precompose A B e Af (backward_transfer A B e Bf) Bf w
      (backward_comparison A B e Bf)
