import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "backward_transfer"
import "../boundary/compatible_sections"

{` A relative equivalence restricts to an equivalence at image endpoints,
with exactly the original forward map. `}
def point_eqv (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (a0 : A0) (a1 : A1)
  : Eqv (A2 a0 a1) (B2 (e0 .to a0) (e1 .to a1))
  ≔
  let b0 ≔ e0 .to a0 in
  let b1 ≔ e1 .to a1 in
  let X ≔ A2 a0 a1 in
  let Y ≔ B2 b0 b1 in
  let f : X → Y ≔ u ↦ e2 .to u in
  from_fibre X Y f
    (v ↦
     let P : X → Type ≔ u ↦ Br eq B2 (f u) v rfl. rfl. in
     let Q : X → Type ≔ u ↦ eq Y (f u) v in
     let D ≔ Pair X P in
     let E ≔ Fibre X Y f v in
     let F : (u : X) → P u → Q u
       ≔ u ↦ graph_bridge B0 B1 B2 b0 b0 b1 b1 rfl. rfl. (f u) v in
     let G : (u : X) → Q u → P u
       ≔ u ↦ graph_unbridge B0 B1 B2 b0 b0 b1 b1 rfl. rfl. (f u) v in
     let H : (u : X) (q : Q u) → eq (Q u) (F u (G u q)) q
       ≔ u ↦ graph_round B0 B1 B2 b0 b0 b1 b1 rfl. rfl. (f u) v in
     retract_contr D E (z ↦ (z .fst, F (z .fst) (z .snd)))
       (z ↦ (z .fst, G (z .fst) (z .snd)))
       (z ↦
        pair_graph_round X P Q F G H (z .fst)
          (F (z .fst) (G (z .fst) (z .snd))) (z .snd) (H (z .fst) (z .snd)))
       (contr_pair_bridge A0 A1 A2 (a ↦ eq B0 (e0 .to a) b0)
          (a ↦ eq B1 (e1 .to a) b1) (a ⤇ Br eq B2 (e2 .to a.2) v)
          (eqv_fibre A0 B0 e0 b0) (eqv_fibre A1 B1 e1 b1)
          (rel eqv_fibre A2 B2 e2 v) a0 a1 rfl. rfl.))

def sigma_path (X : Type) (P : X → Type) (x y : X) (p : eq X x y) (u : P x)
  (v : P y) (q : eq (P y) (outer.tr X P x y p u) v)
  : eq (Pair X P) (x, u) (y, v)
  ≔ match p, q [ rfl., rfl. ↦ rfl. ]

def sigma_contr (X : Type) (P : X → Type) (c : Contr X)
  (d : (x : X) → Contr (P x))
  : Contr (Pair X P)
  ≔ (
  centre ≔ (c .centre, d (c .centre) .centre),
  contract ≔ z ↦
    sigma_path X P (z .fst) (c .centre) (c .contract (z .fst)) (z .snd)
      (d (c .centre) .centre)
      (d (c .centre)
       .contract
         (outer.tr X P (z .fst) (c .centre) (c .contract (z .fst)) (z .snd))))

def over_fibre (X Y : Type) (P : X → Type) (Q : Y → Type) (e : Eqv X Y)
  (F : (x : X) → Eqv (P x) (Q (e .to x))) (x : X) (y : Y)
  (p : eq Y (e .to x) y) (v : Q y)
  : Contr (Pair (P x) (u ↦ eqd Y Q (e .to x) y p (F x .to u) v))
  ≔ match p [ rfl. ↦ eqv_fibre (P x) (Q (e .to x)) (F x) v ]

def BackwardObsFibre (X Y : Type) (P : X → Type) (Q : Y → Type)
  (e : Eqv X Y) (F : (x : X) → Eqv (P x) (Q (e .to x))) (y : Y) (v : Q y)
  : Type
  ≔ Pair (Pair X P)
      (z ↦
       Pair (eq Y (e .to (z .fst)) y)
         (p ↦ eqd Y Q (e .to (z .fst)) y p (F (z .fst) .to (z .snd)) v))

def backward_obs_fibre_contr (X Y : Type) (P : X → Type) (Q : Y → Type)
  (e : Eqv X Y) (F : (x : X) → Eqv (P x) (Q (e .to x))) (y : Y) (v : Q y)
  : Contr (BackwardObsFibre X Y P Q e F y v)
  ≔
  let D ≔ Fibre X Y (e .to) y in
  let H : D → Type
    ≔ z ↦
      Pair (P (z .fst))
        (u ↦ eqd Y Q (e .to (z .fst)) y (z .snd) (F (z .fst) .to u) v) in
  let E ≔ Pair D H in
  let R ≔ BackwardObsFibre X Y P Q e F y v in
  retract_contr E R
    (z ↦ ((z .fst .fst, z .snd .fst), (z .fst .snd, z .snd .snd)))
    (z ↦ ((z .fst .fst, z .snd .fst), (z .fst .snd, z .snd .snd)))
    (z ↦ rfl.)
    (sigma_contr D H (eqv_fibre X Y e y)
       (z ↦ over_fibre X Y P Q e F (z .fst) y (z .snd) v))

def id_eqv (A : Type) : Eqv A A ≔ (
  to ≔ a ↦ a,
  fro ≔ a ↦ a,
  fro_to ≔ a ↦ rfl.,
  to_fro ≔ a ↦ rfl.,
  to_fro_to ≔ a ↦ rfl.)

{` For the backward local problem we index both observations and comparison
codes by the original source input. No choice of inverse input is required. `}
def backward_right_spec (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  : SectionSpec
  ≔ (
  A ≔ A0,
  B ≔ A0,
  e ≔ id_eqv A0,
  O ≔ a ↦ Pair A1 (y ↦ A2 a y),
  Code ≔ a z ↦
    Pair (eq B1 (e1 .to (z .fst)) (Bf2 .trr (e0 .to a)))
      (p ↦
       eqd B1 (y ↦ B2 (e0 .to a) y) (e1 .to (z .fst)) (Bf2 .trr (e0 .to a))
         p (e2 .to (z .snd)) (Bf2 .liftr (e0 .to a))),
  c ≔ a ↦
    backward_obs_fibre_contr A1 B1 (y ↦ A2 a y) (y ↦ B2 (e0 .to a) y) e1
      (y ↦ point_eqv A0 A1 B0 B1 A2 B2 e0 e1 e2 a y) (Bf2 .trr (e0 .to a))
      (Bf2 .liftr (e0 .to a)),
  selected ≔ a ↦ (
    (rel backward_transfer A2 B2 e2 Bf2) .trr a,
    (rel backward_transfer A2 B2 e2 Bf2) .liftr a),
  witness ≔ a ↦ (
    (rel backward_comparison A2 B2 e2 Bf2) .trr a,
    (rel backward_comparison A2 B2 e2 Bf2) .liftr a))

def backward_right_section (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1)
  : CompatibleSection
      (backward_right_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Bf0 Bf1 Bf2)
  ≔ (
  obs ≔ a ↦ (Af2 .trr a, Af2 .liftr a),
  wit ≔ a ↦ (w2 .trr a, w2 .liftr a))

def backward_left_spec (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  : SectionSpec
  ≔ (
  A ≔ A1,
  B ≔ A1,
  e ≔ id_eqv A1,
  O ≔ a ↦ Pair A0 (y ↦ A2 y a),
  Code ≔ a z ↦
    Pair (eq B0 (e0 .to (z .fst)) (Bf2 .trl (e1 .to a)))
      (p ↦
       eqd B0 (y ↦ B2 y (e1 .to a)) (e0 .to (z .fst)) (Bf2 .trl (e1 .to a))
         p (e2 .to (z .snd)) (Bf2 .liftl (e1 .to a))),
  c ≔ a ↦
    backward_obs_fibre_contr A0 B0 (y ↦ A2 y a) (y ↦ B2 y (e1 .to a)) e0
      (y ↦ point_eqv A0 A1 B0 B1 A2 B2 e0 e1 e2 y a) (Bf2 .trl (e1 .to a))
      (Bf2 .liftl (e1 .to a)),
  selected ≔ a ↦ (
    (rel backward_transfer A2 B2 e2 Bf2) .trl a,
    (rel backward_transfer A2 B2 e2 Bf2) .liftl a),
  witness ≔ a ↦ (
    (rel backward_comparison A2 B2 e2 Bf2) .trl a,
    (rel backward_comparison A2 B2 e2 Bf2) .liftl a))

def backward_left_section (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1)
  : CompatibleSection
      (backward_left_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Bf0 Bf1 Bf2)
  ≔ (
  obs ≔ a ↦ (Af2 .trl a, Af2 .liftl a),
  wit ≔ a ↦ (w2 .trl a, w2 .liftl a))

def id_compare_at (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1) (a0 : A0) (a1 : A1)
  (b0 : B0) (b1 : B1) (p0 : eq A0 (e0 .fro b0) a0)
  (p1 : eq A1 (e1 .fro b1) a1)
  : FibrancyComparison (A2 a0 a1) (B2 b0 b1)
      (bridge_equiv_at A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 b0 b1 p0 p1)
      (Af2 .id a0 a1) (Bf2 .id b0 b1)
  ≔ match p0, p1 [ rfl., rfl. ↦ w2 .id b0 b1 ]
