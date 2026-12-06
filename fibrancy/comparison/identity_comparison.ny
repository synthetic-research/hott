import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/compatible_sections"
import "../boundary/hereditary_inhabitance"
import "backward_transfer"
import "backward_specs"
import "forward_specs"

{` Two local choices of the complete transport/lift pair agree at each
input by outer equality. No outer equality of the sections is used. `}
def local_pair_path (s : SectionSpec) (u v : CompatibleSection s)
  (b : s .B)
  : eq (s .O b) (u .obs b) (v .obs b)
  ≔ eq.cat (s .O b) (u .obs b) (s .selected b) (v .obs b) (path_at s u b)
      (eq.inv (s .O b) (v .obs b) (s .selected b) (path_at s v b))

{` The actual identity equivalence is stable under bridge_equiv, including
its specified inverse laws. `}
def bridge_equiv_id_law (A0 A1 : Type) (A2 : Br Type A0 A1) (a0 : A0)
  (a1 : A1)
  : eq (Eqv (A2 a0 a1) (A2 a0 a1))
      (bridge_equiv A0 A1 A2 A0 A1 A2 (id_eqv A0) (id_eqv A1)
         (rel id_eqv A2) a0 a1) (id_eqv (A2 a0 a1))
  ≔ rfl.

def comparison_refl (A : Type) (f : isFibrant A)
  : FibrancyComparison A A (id_eqv A) f f
  ≔ [
| .trr.p ↦ a ↦ rfl.
| .liftr.p ↦ a ↦ rfl.
| .trl.p ↦ a ↦ rfl.
| .liftl.p ↦ a ↦ rfl.
| .id.p ↦ a b ↦ comparison_refl (A.2 a b) (f.2 .id a b)]

{` Cancel a common source comparison at one actual bridge. `}
def common_source_right (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1) (Cf0 : isFibrant B0) (Cf1 : isFibrant B1)
  (Cf2 : Br isFibrant B2 Cf0 Cf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1)
  (v0 : FibrancyComparison A0 B0 e0 Af0 Cf0)
  (v1 : FibrancyComparison A1 B1 e1 Af1 Cf1)
  (v2 : Br FibrancyComparison A2 B2 e2 Af2 Cf2 v0 v1) (b : B0)
  : PairCode B1 (y ↦ B2 b y) (Bf2 .trr b, Bf2 .liftr b)
      (Cf2 .trr b, Cf2 .liftr b)
  ≔
  let s ≔ forward_right_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 in
  let u
    ≔ forward_right_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1
        Bf2 w0 w1 w2 in
  let v
    ≔ forward_right_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Cf0 Cf1
        Cf2 v0 v1 v2 in
  pair_encode B1 (y ↦ B2 b y) (u .obs b) (v .obs b)
    (local_pair_path s u v b)

def common_source_left (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1) (Cf0 : isFibrant B0) (Cf1 : isFibrant B1)
  (Cf2 : Br isFibrant B2 Cf0 Cf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1)
  (v0 : FibrancyComparison A0 B0 e0 Af0 Cf0)
  (v1 : FibrancyComparison A1 B1 e1 Af1 Cf1)
  (v2 : Br FibrancyComparison A2 B2 e2 Af2 Cf2 v0 v1) (b : B1)
  : PairCode B0 (y ↦ B2 y b) (Bf2 .trl b, Bf2 .liftl b)
      (Cf2 .trl b, Cf2 .liftl b)
  ≔
  let s ≔ forward_left_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 in
  let u
    ≔ forward_left_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1
        Bf2 w0 w1 w2 in
  let v
    ≔ forward_left_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Cf0 Cf1
        Cf2 v0 v1 v2 in
  pair_encode B0 (y ↦ B2 y b) (u .obs b) (v .obs b)
    (local_pair_path s u v b)

{` The result is an actual identity FibrancyComparison, not an equality of the
fibrancy codata or a statement about a projected record. `}
def comparison_common_source (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf Cf : isFibrant B) (w : FibrancyComparison A B e Af Bf)
  (v : FibrancyComparison A B e Af Cf)
  : FibrancyComparison B B (id_eqv B) Bf Cf
  ≔ [
| .trr.p ↦ b ↦
    (common_source_right A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2
       Bf.0 Bf.1 Bf.2 Cf.0 Cf.1 Cf.2 w.0 w.1 w.2 v.0 v.1 v.2 b) .fst
| .liftr.p ↦ b ↦
    (common_source_right A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2
       Bf.0 Bf.1 Bf.2 Cf.0 Cf.1 Cf.2 w.0 w.1 w.2 v.0 v.1 v.2 b) .snd
| .trl.p ↦ b ↦
    (common_source_left A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2
       Bf.0 Bf.1 Bf.2 Cf.0 Cf.1 Cf.2 w.0 w.1 w.2 v.0 v.1 v.2 b) .fst
| .liftl.p ↦ b ↦
    (common_source_left A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2
       Bf.0 Bf.1 Bf.2 Cf.0 Cf.1 Cf.2 w.0 w.1 w.2 v.0 v.1 v.2 b) .snd
| .id.p ↦ b0 b1 ↦
    comparison_common_source (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
      (bridge_equiv A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
      (Af.2 .id (e.0 .fro b0) (e.1 .fro b1)) (Bf.2 .id b0 b1)
      (Cf.2 .id b0 b1) (w.2 .id b0 b1) (v.2 .id b0 b1)]

{` Cancel a common target using the backward local contractible pairs. `}
def common_target_right (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Cf0 : isFibrant A0) (Cf1 : isFibrant A1)
  (Cf2 : Br isFibrant A2 Cf0 Cf1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1)
  (v0 : FibrancyComparison A0 B0 e0 Cf0 Bf0)
  (v1 : FibrancyComparison A1 B1 e1 Cf1 Bf1)
  (v2 : Br FibrancyComparison A2 B2 e2 Cf2 Bf2 v0 v1) (a : A0)
  : PairCode A1 (y ↦ A2 a y) (Af2 .trr a, Af2 .liftr a)
      (Cf2 .trr a, Cf2 .liftr a)
  ≔
  let s ≔ backward_right_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Bf0 Bf1 Bf2 in
  let u
    ≔ backward_right_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1
        Bf2 w0 w1 w2 in
  let v
    ≔ backward_right_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Cf0 Cf1 Cf2 Bf0 Bf1
        Bf2 v0 v1 v2 in
  pair_encode A1 (y ↦ A2 a y) (u .obs a) (v .obs a)
    (local_pair_path s u v a)

def common_target_left (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Cf0 : isFibrant A0) (Cf1 : isFibrant A1)
  (Cf2 : Br isFibrant A2 Cf0 Cf1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1)
  (v0 : FibrancyComparison A0 B0 e0 Cf0 Bf0)
  (v1 : FibrancyComparison A1 B1 e1 Cf1 Bf1)
  (v2 : Br FibrancyComparison A2 B2 e2 Cf2 Bf2 v0 v1) (a : A1)
  : PairCode A0 (y ↦ A2 y a) (Af2 .trl a, Af2 .liftl a)
      (Cf2 .trl a, Cf2 .liftl a)
  ≔
  let s ≔ backward_left_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Bf0 Bf1 Bf2 in
  let u
    ≔ backward_left_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1
        Bf2 w0 w1 w2 in
  let v
    ≔ backward_left_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Cf0 Cf1 Cf2 Bf0 Bf1
        Bf2 v0 v1 v2 in
  pair_encode A0 (y ↦ A2 y a) (u .obs a) (v .obs a)
    (local_pair_path s u v a)

def comparison_common_target (A B : Type) (e : Eqv A B)
  (Af Cf : isFibrant A) (Bf : isFibrant B)
  (w : FibrancyComparison A B e Af Bf) (v : FibrancyComparison A B e Cf Bf)
  : FibrancyComparison A A (id_eqv A) Af Cf
  ≔ [
| .trr.p ↦ a ↦
    (common_target_right A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2
       Cf.0 Cf.1 Cf.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 v.0 v.1 v.2 a) .fst
| .liftr.p ↦ a ↦
    (common_target_right A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2
       Cf.0 Cf.1 Cf.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 v.0 v.1 v.2 a) .snd
| .trl.p ↦ a ↦
    (common_target_left A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2
       Cf.0 Cf.1 Cf.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 v.0 v.1 v.2 a) .fst
| .liftl.p ↦ a ↦
    (common_target_left A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2
       Cf.0 Cf.1 Cf.2 Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 v.0 v.1 v.2 a) .snd
| .id.p ↦ a0 a1 ↦
    let b0 ≔ e.0 .to a0 in
    let b1 ≔ e.1 .to a1 in
    let p0 ≔ e.0 .fro_to a0 in
    let p1 ≔ e.1 .fro_to a1 in
    comparison_common_target (A.2 a0 a1) (B.2 b0 b1)
      (bridge_equiv_at A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 a0 a1 b0 b1 p0
         p1) (Af.2 .id a0 a1) (Cf.2 .id a0 a1) (Bf.2 .id b0 b1)
      (id_compare_at A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Af.0 Af.1 Af.2
         Bf.0 Bf.1 Bf.2 w.0 w.1 w.2 a0 a1 b0 b1 p0 p1)
      (id_compare_at A.0 A.1 B.0 B.1 A.2 B.2 e.0 e.1 e.2 Cf.0 Cf.1 Cf.2
         Bf.0 Bf.1 Bf.2 v.0 v.1 v.2 a0 a1 b0 b1 p0 p1)]
