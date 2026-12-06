import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/compatible_sections"
import "../boundary/hereditary_inhabitance"
import "forward_specs"
import "backward_transfer"
import "backward_specs"
import "identity_comparison"
import "comparison_composition"

{` Equality of complete comparison codes implies the expected triangle,
not merely equality of the chosen transport values. `}
def code_right_unit (X : Type) (P : X → Type) (a b : X) (u : P a) (v : P b)
  (p : eq X a b) (q : eqd X P a b p u v)
  : eq (PairCode X P (a, u) (b, v))
      (pair_code_cat X P (a, u) (b, v) (b, v) (p, q) (rfl., rfl.)) (p, q)
  ≔ match p, q [ rfl., rfl. ↦ rfl. ]

def CodeTuple (X : Type) (P : X → Type) (t : Pair X P) : Type
  ≔ Pair (Pair X P) (PairCode X P t)

def code_triangle (X : Type) (P : X → Type) (t : Pair X P)
  (u v w : CodeTuple X P t) (p : eq (CodeTuple X P t) u w)
  (q : eq (CodeTuple X P t) v w)
  : eq (PairCode X P t (v .fst))
      (pair_code_cat X P t (u .fst) (v .fst) (u .snd)
         (pair_encode X P (u .fst) (v .fst)
            (eq.cat (Pair X P) (u .fst) (w .fst) (v .fst)
               (outer.ap (CodeTuple X P t) (Pair X P) (z ↦ z .fst) u w p)
               (eq.inv (Pair X P) (v .fst) (w .fst)
                  (outer.ap (CodeTuple X P t) (Pair X P) (z ↦ z .fst) v w q)))))
      (v .snd)
  ≔ match p, q [
| rfl., rfl. ↦
    code_right_unit X P (t .fst) (u .fst .fst) (t .snd) (u .fst .snd)
      (u .snd .fst) (u .snd .snd)]

{` The actual local path uses tuple equality at the image input. The
image law is essential: a chosen inverse input need not be judgmental. `}
def local_pair_path_image (s : SectionSpec) (u v : CompatibleSection s)
  (a : s .A)
  : eq (eq (s .O (s .e .to a)) (u .obs (s .e .to a)) (v .obs (s .e .to a)))
      (local_pair_path s u v (s .e .to a))
      (eq.cat (s .O (s .e .to a)) (u .obs (s .e .to a))
         (s .selected (s .e .to a)) (v .obs (s .e .to a))
         (path_at_image s u a)
         (eq.inv (s .O (s .e .to a)) (v .obs (s .e .to a))
            (s .selected (s .e .to a)) (path_at_image s v a)))
  ≔
  let Y ≔ s .O (s .e .to a) in
  let x ≔ u .obs (s .e .to a) in
  let y ≔ v .obs (s .e .to a) in
  let z ≔ s .selected (s .e .to a) in
  ap_two (eq Y x z) (eq Y y z) (eq Y x y)
    (p q ↦ eq.cat Y x z y p (eq.inv Y y z q)) (path_at s u (s .e .to a))
    (path_at_image s u a) (path_at s v (s .e .to a)) (path_at_image s v a)
    (path_image_law s u a) (path_image_law s v a)

{` Exact local cancellation triangle at an arbitrary actual right input. `}
def common_source_right_triangle (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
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
  (v2 : Br FibrancyComparison A2 B2 e2 Af2 Cf2 v0 v1) (a : A0)
  : let X ≔ B1 in
    let P : X → Type ≔ (y ↦ B2 (e0 .to a) y) in
    let t : Pair X P ≔ (e1 .to (Af2 .trr a), e2 .to (Af2 .liftr a)) in
    let u : Pair X P ≔ (Bf2 .trr (e0 .to a), Bf2 .liftr (e0 .to a)) in
    let v : Pair X P ≔ (Cf2 .trr (e0 .to a), Cf2 .liftr (e0 .to a)) in
    eq (PairCode X P t v)
      (pair_code_cat X P t u v (w2 .trr a, w2 .liftr a)
         (common_source_right A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0
            Bf1 Bf2 Cf0 Cf1 Cf2 w0 w1 w2 v0 v1 v2 (e0 .to a)))
      (v2 .trr a, v2 .liftr a)
  ≔
  let X ≔ B1 in
  let P : X → Type ≔ (y ↦ B2 (e0 .to a) y) in
  let t : Pair X P ≔ (e1 .to (Af2 .trr a), e2 .to (Af2 .liftr a)) in
  let s ≔ forward_right_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 in
  let u
    ≔ forward_right_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1
        Bf2 w0 w1 w2 in
  let v
    ≔ forward_right_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Cf0 Cf1
        Cf2 v0 v1 v2 in
  let U ≔ compatible_section_tuple s u a in
  let V ≔ compatible_section_tuple s v a in
  let W ≔ selected_tuple s a in
  let D ≔ PairCode X P t (V .fst) in
  let F : eq (Pair X P) (U .fst) (V .fst) → D
    ≔ p ↦
      pair_code_cat X P t (U .fst) (V .fst) (U .snd)
        (pair_encode X P (U .fst) (V .fst) p) in
  let p ≔ local_pair_path s u v (e0 .to a) in
  let q
    ≔ eq.cat (Pair X P) (U .fst) (W .fst) (V .fst) (path_at_image s u a)
        (eq.inv (Pair X P) (V .fst) (W .fst) (path_at_image s v a)) in
  eq.cat D (F p) (F q) (V .snd)
    (outer.ap (eq (Pair X P) (U .fst) (V .fst)) D F p q
       (local_pair_path_image s u v a))
    (code_triangle X P t U V W (tuple_path s u a) (tuple_path s v a))

{` Exact local cancellation triangle at an arbitrary actual left input. `}
def common_source_left_triangle (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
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
  (v2 : Br FibrancyComparison A2 B2 e2 Af2 Cf2 v0 v1) (a : A1)
  : let X ≔ B0 in
    let P : X → Type ≔ (y ↦ B2 y (e1 .to a)) in
    let t : Pair X P ≔ (e0 .to (Af2 .trl a), e2 .to (Af2 .liftl a)) in
    let u : Pair X P ≔ (Bf2 .trl (e1 .to a), Bf2 .liftl (e1 .to a)) in
    let v : Pair X P ≔ (Cf2 .trl (e1 .to a), Cf2 .liftl (e1 .to a)) in
    eq (PairCode X P t v)
      (pair_code_cat X P t u v (w2 .trl a, w2 .liftl a)
         (common_source_left A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1
            Bf2 Cf0 Cf1 Cf2 w0 w1 w2 v0 v1 v2 (e1 .to a)))
      (v2 .trl a, v2 .liftl a)
  ≔
  let X ≔ B0 in
  let P : X → Type ≔ (y ↦ B2 y (e1 .to a)) in
  let t : Pair X P ≔ (e0 .to (Af2 .trl a), e2 .to (Af2 .liftl a)) in
  let s ≔ forward_left_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 in
  let u
    ≔ forward_left_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1
        Bf2 w0 w1 w2 in
  let v
    ≔ forward_left_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Cf0 Cf1
        Cf2 v0 v1 v2 in
  let U ≔ compatible_section_tuple s u a in
  let V ≔ compatible_section_tuple s v a in
  let W ≔ selected_tuple s a in
  let D ≔ PairCode X P t (V .fst) in
  let F : eq (Pair X P) (U .fst) (V .fst) → D
    ≔ p ↦
      pair_code_cat X P t (U .fst) (V .fst) (U .snd)
        (pair_encode X P (U .fst) (V .fst) p) in
  let p ≔ local_pair_path s u v (e1 .to a) in
  let q
    ≔ eq.cat (Pair X P) (U .fst) (W .fst) (V .fst) (path_at_image s u a)
        (eq.inv (Pair X P) (V .fst) (W .fst) (path_at_image s v a)) in
  eq.cat D (F p) (F q) (V .snd)
    (outer.ap (eq (Pair X P) (U .fst) (V .fst)) D F p q
       (local_pair_path_image s u v a))
    (code_triangle X P t U V W (tuple_path s u a) (tuple_path s v a))

def code_left_unit (X : Type) (P : X → Type) (a b : X) (u : P a) (v : P b)
  (p : eq X a b) (q : eqd X P a b p u v)
  : eq (PairCode X P (a, u) (b, v))
      (pair_code_cat X P (a, u) (a, u) (b, v) (rfl., rfl.) (p, q)) (p, q)
  ≔ match p, q [ rfl., rfl. ↦ rfl. ]

def ReverseCodeTuple (D X : Type) (P : X → Type) (F : D → Pair X P)
  (t : Pair X P)
  : Type
  ≔ Pair D (z ↦ PairCode X P (F z) t)

def reverse_code_triangle (D X : Type) (P : X → Type) (F : D → Pair X P)
  (t : Pair X P) (u v w : ReverseCodeTuple D X P F t)
  (p : eq (ReverseCodeTuple D X P F t) u w)
  (q : eq (ReverseCodeTuple D X P F t) v w)
  : eq (PairCode X P (F (u .fst)) t)
      (pair_code_cat X P (F (u .fst)) (F (v .fst)) t
         (pair_encode X P (F (u .fst)) (F (v .fst))
            (outer.ap D (Pair X P) F (u .fst) (v .fst)
               (eq.cat D (u .fst) (w .fst) (v .fst)
                  (outer.ap (ReverseCodeTuple D X P F t) D (z ↦ z .fst) u w
                     p)
                  (eq.inv D (v .fst) (w .fst)
                     (outer.ap (ReverseCodeTuple D X P F t) D (z ↦ z .fst)
                        v w q))))) (v .snd)) (u .snd)
  ≔ match p, q [
| rfl., rfl. ↦
    code_left_unit X P (F (u .fst) .fst) (t .fst) (F (u .fst) .snd)
      (t .snd) (u .snd .fst) (u .snd .snd)]

{` Exact reverse cancellation triangle: precompose v with the
common-target comparison from w to v to recover the local code of w. `}
def common_target_right_triangle (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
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
  : let X ≔ B1 in
    let P : X → Type ≔ (y ↦ B2 (e0 .to a) y) in
    let t : Pair X P ≔ (Bf2 .trr (e0 .to a), Bf2 .liftr (e0 .to a)) in
    let u : Pair X P ≔ (e1 .to (Af2 .trr a), e2 .to (Af2 .liftr a)) in
    eq (PairCode X P u t)
      (pre_right A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Cf0 Cf1 Cf2 Bf0 Bf1
         Bf2 (comparison_common_target A0 B0 e0 Af0 Cf0 Bf0 w0 v0)
         (comparison_common_target A1 B1 e1 Af1 Cf1 Bf1 w1 v1)
         (rel comparison_common_target A2 B2 e2 Af2 Cf2 Bf2 w2 v2) v0 v1 v2
         a) (w2 .trr a, w2 .liftr a)
  ≔
  let X ≔ B1 in
  let P : X → Type ≔ (y ↦ B2 (e0 .to a) y) in
  let D ≔ Pair A1 (y ↦ A2 a y) in
  let F : D → Pair X P ≔ z ↦ (e1 .to (z .fst), e2 .to (z .snd)) in
  let t : Pair X P ≔ (Bf2 .trr (e0 .to a), Bf2 .liftr (e0 .to a)) in
  let s ≔ backward_right_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Bf0 Bf1 Bf2 in
  let u
    ≔ backward_right_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1
        Bf2 w0 w1 w2 in
  let v
    ≔ backward_right_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Cf0 Cf1 Cf2 Bf0 Bf1
        Bf2 v0 v1 v2 in
  let U ≔ compatible_section_tuple s u a in
  let V ≔ compatible_section_tuple s v a in
  let W ≔ selected_tuple s a in
  let C ≔ PairCode X P (F (U .fst)) t in
  let H : eq D (U .fst) (V .fst) → C
    ≔ p ↦
      pair_code_cat X P (F (U .fst)) (F (V .fst)) t
        (pair_encode X P (F (U .fst)) (F (V .fst))
           (outer.ap D (Pair X P) F (U .fst) (V .fst) p)) (V .snd) in
  let p ≔ local_pair_path s u v a in
  let q
    ≔ eq.cat D (U .fst) (W .fst) (V .fst) (path_at_image s u a)
        (eq.inv D (V .fst) (W .fst) (path_at_image s v a)) in
  let k ≔ pair_encode A1 (y ↦ A2 a y) (U .fst) (V .fst) p in
  let pp
    ≔ pair_decode A1 (y ↦ A2 a y) (U .fst) (V .fst) (k .fst) (k .snd) in
  eq.cat C (H pp) (H p) (U .snd)
    (outer.ap (eq D (U .fst) (V .fst)) C H pp p
       (pair_round A1 (y ↦ A2 a y) (U .fst) (V .fst) p))
    (eq.cat C (H p) (H q) (U .snd)
       (outer.ap (eq D (U .fst) (V .fst)) C H p q
          (local_pair_path_image s u v a))
       (reverse_code_triangle D X P F t U V W (tuple_path s u a)
          (tuple_path s v a)))

{` Exact reverse cancellation triangle: precompose v with the
common-target comparison from w to v to recover the local code of w. `}
def common_target_left_triangle (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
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
  : let X ≔ B0 in
    let P : X → Type ≔ (y ↦ B2 y (e1 .to a)) in
    let t : Pair X P ≔ (Bf2 .trl (e1 .to a), Bf2 .liftl (e1 .to a)) in
    let u : Pair X P ≔ (e0 .to (Af2 .trl a), e2 .to (Af2 .liftl a)) in
    eq (PairCode X P u t)
      (pre_left A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Cf0 Cf1 Cf2 Bf0 Bf1
         Bf2 (comparison_common_target A0 B0 e0 Af0 Cf0 Bf0 w0 v0)
         (comparison_common_target A1 B1 e1 Af1 Cf1 Bf1 w1 v1)
         (rel comparison_common_target A2 B2 e2 Af2 Cf2 Bf2 w2 v2) v0 v1 v2
         a) (w2 .trl a, w2 .liftl a)
  ≔
  let X ≔ B0 in
  let P : X → Type ≔ (y ↦ B2 y (e1 .to a)) in
  let D ≔ Pair A0 (y ↦ A2 y a) in
  let F : D → Pair X P ≔ z ↦ (e0 .to (z .fst), e2 .to (z .snd)) in
  let t : Pair X P ≔ (Bf2 .trl (e1 .to a), Bf2 .liftl (e1 .to a)) in
  let s ≔ backward_left_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Bf0 Bf1 Bf2 in
  let u
    ≔ backward_left_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1
        Bf2 w0 w1 w2 in
  let v
    ≔ backward_left_section A0 A1 B0 B1 A2 B2 e0 e1 e2 Cf0 Cf1 Cf2 Bf0 Bf1
        Bf2 v0 v1 v2 in
  let U ≔ compatible_section_tuple s u a in
  let V ≔ compatible_section_tuple s v a in
  let W ≔ selected_tuple s a in
  let C ≔ PairCode X P (F (U .fst)) t in
  let H : eq D (U .fst) (V .fst) → C
    ≔ p ↦
      pair_code_cat X P (F (U .fst)) (F (V .fst)) t
        (pair_encode X P (F (U .fst)) (F (V .fst))
           (outer.ap D (Pair X P) F (U .fst) (V .fst) p)) (V .snd) in
  let p ≔ local_pair_path s u v a in
  let q
    ≔ eq.cat D (U .fst) (W .fst) (V .fst) (path_at_image s u a)
        (eq.inv D (V .fst) (W .fst) (path_at_image s v a)) in
  let k ≔ pair_encode A0 (y ↦ A2 y a) (U .fst) (V .fst) p in
  let pp
    ≔ pair_decode A0 (y ↦ A2 y a) (U .fst) (V .fst) (k .fst) (k .snd) in
  eq.cat C (H pp) (H p) (U .snd)
    (outer.ap (eq D (U .fst) (V .fst)) C H pp p
       (pair_round A0 (y ↦ A2 y a) (U .fst) (V .fst) p))
    (eq.cat C (H p) (H q) (U .snd)
       (outer.ap (eq D (U .fst) (V .fst)) C H p q
          (local_pair_path_image s u v a))
       (reverse_code_triangle D X P F t U V W (tuple_path s u a)
          (tuple_path s v a)))
