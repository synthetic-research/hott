import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "observations"

{` Right and left observation fibres on a degenerate fibrancy bridge. `}
def RightObsFibre (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A)
  : Type
  ≔ ObsFibre B (b ↦ Br B (e .to a) b) (e .to ((rel Af) .trr a))
      ((rel e) .to ((rel Af) .liftr a))

def right_contr (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A)
  : Contr (RightObsFibre A B e Af a)
  ≔ local_right A A B B (rel A) (rel B) e e (rel e) Af Af (rel Af) a

def right_observation (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf) (a : A)
  : RightObsFibre A B e Af a
  ≔ (
  ((rel Bf) .trr (e .to a), (rel Bf) .liftr (e .to a)),
  ((rel w) .trr a, (rel w) .liftr a))

def right_square (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1) (a0 : A0) (a1 : A1)
  (a2 : A2 a0 a1)
  : Contr
      ((rel RightObsFibre A2 B2 e2 Af2 a2)
         (right_observation A0 B0 e0 Af0 Bf0 w0 a0)
         (right_observation A1 B1 e1 Af1 Bf1 w1 a1))
  ≔ contr_bridge (RightObsFibre A0 B0 e0 Af0 a0)
      (RightObsFibre A1 B1 e1 Af1 a1) (rel RightObsFibre A2 B2 e2 Af2 a2)
      (right_contr A0 B0 e0 Af0 a0) (right_contr A1 B1 e1 Af1 a1)
      (rel right_contr A2 B2 e2 Af2 a2)
      (right_observation A0 B0 e0 Af0 Bf0 w0 a0)
      (right_observation A1 B1 e1 Af1 Bf1 w1 a1)

{` The analogous left observation. `}
def LeftObsFibre (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A)
  : Type
  ≔ ObsFibre B (b ↦ Br B b (e .to a)) (e .to ((rel Af) .trl a))
      ((rel e) .to ((rel Af) .liftl a))

def left_contr (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A)
  : Contr (LeftObsFibre A B e Af a)
  ≔ local_left A A B B (rel A) (rel B) e e (rel e) Af Af (rel Af) a

def left_observation (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf) (a : A)
  : LeftObsFibre A B e Af a
  ≔ (
  ((rel Bf) .trl (e .to a), (rel Bf) .liftl (e .to a)),
  ((rel w) .trl a, (rel w) .liftl a))

def left_square (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1) (a0 : A0) (a1 : A1)
  (a2 : A2 a0 a1)
  : Contr
      ((rel LeftObsFibre A2 B2 e2 Af2 a2)
         (left_observation A0 B0 e0 Af0 Bf0 w0 a0)
         (left_observation A1 B1 e1 Af1 Bf1 w1 a1))
  ≔ contr_bridge (LeftObsFibre A0 B0 e0 Af0 a0)
      (LeftObsFibre A1 B1 e1 Af1 a1) (rel LeftObsFibre A2 B2 e2 Af2 a2)
      (left_contr A0 B0 e0 Af0 a0) (left_contr A1 B1 e1 Af1 a1)
      (rel left_contr A2 B2 e2 Af2 a2)
      (left_observation A0 B0 e0 Af0 Bf0 w0 a0)
      (left_observation A1 B1 e1 Af1 Bf1 w1 a1)

{` At a fixed input, compare the *whole* target observation to the
canonical transferred observation, using paths of the ObsFibre. `}
def RightPair (B : Type) (b : B) : Type ≔ Pair B (y ↦ Br B b y)

def LeftPair (B : Type) (b : B) : Type ≔ Pair B (y ↦ Br B y b)

def right_pair (B : Type) (Bf : isFibrant B) (b : B) : RightPair B b ≔ (
  (rel Bf) .trr b,
  (rel Bf) .liftr b)

def left_pair (B : Type) (Bf : isFibrant B) (b : B) : LeftPair B b ≔ (
  (rel Bf) .trl b,
  (rel Bf) .liftl b)

def right_tuple_path (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf) (a : A)
  : eq (RightObsFibre A B e Af a) (right_observation A B e Af Bf w a)
      (right_observation A B e Af (forward_transfer A B e Af)
         (forward_comparison A B e Af) a)
  ≔
  let F ≔ RightObsFibre A B e Af a in
  let c ≔ right_contr A B e Af a in
  let u ≔ right_observation A B e Af Bf w a in
  let v
    ≔ right_observation A B e Af (forward_transfer A B e Af)
        (forward_comparison A B e Af) a in
  eq.cat F u (c .centre) v (c .contract u)
    (eq.inv F v (c .centre) (c .contract v))

def right_path_at_image (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf) (a : A)
  : eq (RightPair B (e .to a)) (right_pair B Bf (e .to a))
      (right_pair B (forward_transfer A B e Af) (e .to a))
  ≔ outer.ap (RightObsFibre A B e Af a) (RightPair B (e .to a))
      (z ↦ z .fst) (right_observation A B e Af Bf w a)
      (right_observation A B e Af (forward_transfer A B e Af)
         (forward_comparison A B e Af) a)
      (right_tuple_path A B e Af Bf w a)

def left_tuple_path (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf) (a : A)
  : eq (LeftObsFibre A B e Af a) (left_observation A B e Af Bf w a)
      (left_observation A B e Af (forward_transfer A B e Af)
         (forward_comparison A B e Af) a)
  ≔
  let F ≔ LeftObsFibre A B e Af a in
  let c ≔ left_contr A B e Af a in
  let u ≔ left_observation A B e Af Bf w a in
  let v
    ≔ left_observation A B e Af (forward_transfer A B e Af)
        (forward_comparison A B e Af) a in
  eq.cat F u (c .centre) v (c .contract u)
    (eq.inv F v (c .centre) (c .contract v))

def left_path_at_image (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf) (a : A)
  : eq (LeftPair B (e .to a)) (left_pair B Bf (e .to a))
      (left_pair B (forward_transfer A B e Af) (e .to a))
  ≔ outer.ap (LeftObsFibre A B e Af a) (LeftPair B (e .to a)) (z ↦ z .fst)
      (left_observation A B e Af Bf w a)
      (left_observation A B e Af (forward_transfer A B e Af)
         (forward_comparison A B e Af) a) (left_tuple_path A B e Af Bf w a)

def right_path (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf) (b : B)
  : eq (RightPair B b) (right_pair B Bf b)
      (right_pair B (forward_transfer A B e Af) b)
  ≔ outer.tr B
      (b ↦
       eq (RightPair B b) (right_pair B Bf b)
         (right_pair B (forward_transfer A B e Af) b)) (e .to (e .fro b)) b
      (e .to_fro b) (right_path_at_image A B e Af Bf w (e .fro b))

def left_path (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf) (b : B)
  : eq (LeftPair B b) (left_pair B Bf b)
      (left_pair B (forward_transfer A B e Af) b)
  ≔ outer.tr B
      (b ↦
       eq (LeftPair B b) (left_pair B Bf b)
         (left_pair B (forward_transfer A B e Af) b)) (e .to (e .fro b)) b
      (e .to_fro b) (left_path_at_image A B e Af Bf w (e .fro b))

{` Direct, arbitrary-boundary higher observations in the dimension
transverse to the supplied fibrancy bridge. The boundary correction
is on two local dependent pairs, not on whole fibrancy structures. `}
def right_cross (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1) (b0 : B0) (b1 : B1)
  (b2 : B2 b0 b1)
  : Br RightPair B2 b2 (right_pair B0 Bf0 b0) (right_pair B1 Bf1 b1)
  ≔ bridge_back (RightPair B0 b0) (RightPair B1 b1) (rel RightPair B2 b2)
      (right_pair B0 Bf0 b0)
      (right_pair B0 (forward_transfer A0 B0 e0 Af0) b0)
      (right_pair B1 Bf1 b1)
      (right_pair B1 (forward_transfer A1 B1 e1 Af1) b1)
      (right_path A0 B0 e0 Af0 Bf0 w0 b0)
      (right_path A1 B1 e1 Af1 Bf1 w1 b1)
      (rel right_pair B2 (rel forward_transfer A2 B2 e2 Af2) b2)

def left_cross (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1) (b0 : B0) (b1 : B1)
  (b2 : B2 b0 b1)
  : Br LeftPair B2 b2 (left_pair B0 Bf0 b0) (left_pair B1 Bf1 b1)
  ≔ bridge_back (LeftPair B0 b0) (LeftPair B1 b1) (rel LeftPair B2 b2)
      (left_pair B0 Bf0 b0)
      (left_pair B0 (forward_transfer A0 B0 e0 Af0) b0)
      (left_pair B1 Bf1 b1)
      (left_pair B1 (forward_transfer A1 B1 e1 Af1) b1)
      (left_path A0 B0 e0 Af0 Bf0 w0 b0) (left_path A1 B1 e1 Af1 Bf1 w1 b1)
      (rel left_pair B2 (rel forward_transfer A2 B2 e2 Af2) b2)

{` Extension of a dependent section across a coherent equivalence agrees
with that section on image points. This uses the triangle, not UIP. `}
def image_coherence (A B : Type) (f : A → B) (P : B → Type)
  (H : (a : A) → P (f a)) (a' a : A) (p : eq A a' a)
  (q : eq B (f a') (f a))
  (h : eq (eq B (f a') (f a)) (outer.ap A B f a' a p) q)
  : eq (P (f a)) (outer.tr B P (f a') (f a) q (H a')) (H a)
  ≔ match h, p [ rfl., rfl. ↦ rfl. ]

def bridge_back_natural (F0 F1 D0 D1 : Type) (F2 : Br Type F0 F1)
  (D2 : Br Type D0 D1) (h0 : F0 → D0) (h1 : F1 → D1)
  (h2 : Br ((X Y ↦ X → Y) : (X Y : Type) → Type) F2 D2 h0 h1) (u0 v0 : F0)
  (u1 v1 : F1) (p0 : eq F0 u0 v0) (p1 : eq F1 u1 v1) (v2 : F2 v0 v1)
  : eq (D2 (h0 u0) (h1 u1))
      (h2 (bridge_back F0 F1 F2 u0 v0 u1 v1 p0 p1 v2))
      (bridge_back D0 D1 D2 (h0 u0) (h0 v0) (h1 u1) (h1 v1)
         (outer.ap F0 D0 h0 u0 v0 p0) (outer.ap F1 D1 h1 u1 v1 p1) (h2 v2))
  ≔ match p0, p1 [ rfl., rfl. ↦ rfl. ]

def bridge_back_repath (D0 D1 : Type) (D2 : Br Type D0 D1) (u0 v0 : D0)
  (u1 v1 : D1) (p0 q0 : eq D0 u0 v0) (p1 q1 : eq D1 u1 v1)
  (h0 : eq (eq D0 u0 v0) p0 q0) (h1 : eq (eq D1 u1 v1) p1 q1)
  (v2 : D2 v0 v1)
  : eq (D2 u0 u1) (bridge_back D0 D1 D2 u0 v0 u1 v1 p0 p1 v2)
      (bridge_back D0 D1 D2 u0 v0 u1 v1 q0 q1 v2)
  ≔ match h0, h1 [ rfl., rfl. ↦ rfl. ]

def right_image_law (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf) (a : A)
  : eq
      (eq (RightPair B (e .to a)) (right_pair B Bf (e .to a))
         (right_pair B (forward_transfer A B e Af) (e .to a)))
      (right_path A B e Af Bf w (e .to a))
      (right_path_at_image A B e Af Bf w a)
  ≔ image_coherence A B (e .to)
      (b ↦
       eq (RightPair B b) (right_pair B Bf b)
         (right_pair B (forward_transfer A B e Af) b))
      (right_path_at_image A B e Af Bf w) (e .fro (e .to a)) a
      (e .fro_to a) (e .to_fro (e .to a)) (e .to_fro_to a)

def right_full_cross (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1) (a0 : A0) (a1 : A1)
  (a2 : A2 a0 a1)
  : (rel RightObsFibre A2 B2 e2 Af2 a2)
      (right_observation A0 B0 e0 Af0 Bf0 w0 a0)
      (right_observation A1 B1 e1 Af1 Bf1 w1 a1)
  ≔ bridge_back (RightObsFibre A0 B0 e0 Af0 a0)
      (RightObsFibre A1 B1 e1 Af1 a1) (rel RightObsFibre A2 B2 e2 Af2 a2)
      (right_observation A0 B0 e0 Af0 Bf0 w0 a0)
      (right_observation A0 B0 e0 Af0 (forward_transfer A0 B0 e0 Af0)
         (forward_comparison A0 B0 e0 Af0) a0)
      (right_observation A1 B1 e1 Af1 Bf1 w1 a1)
      (right_observation A1 B1 e1 Af1 (forward_transfer A1 B1 e1 Af1)
         (forward_comparison A1 B1 e1 Af1) a1)
      (right_tuple_path A0 B0 e0 Af0 Bf0 w0 a0)
      (right_tuple_path A1 B1 e1 Af1 Bf1 w1 a1)
      (rel right_observation A2 B2 e2 Af2
         (rel forward_transfer A2 B2 e2 Af2)
         (rel forward_comparison A2 B2 e2 Af2) a2)

def right_cross_coherence (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1) (a0 : A0) (a1 : A1)
  (a2 : A2 a0 a1)
  : eq
      (Br RightPair B2 (e2 .to a2) (right_pair B0 Bf0 (e0 .to a0))
         (right_pair B1 Bf1 (e1 .to a1)))
      ((right_full_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0
          w1 a0 a1 a2) .fst)
      (right_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
         (e0 .to a0) (e1 .to a1) (e2 .to a2))
  ≔
  let F0 ≔ RightObsFibre A0 B0 e0 Af0 a0 in
  let F1 ≔ RightObsFibre A1 B1 e1 Af1 a1 in
  let F2 ≔ rel RightObsFibre A2 B2 e2 Af2 a2 in
  let D0 ≔ RightPair B0 (e0 .to a0) in
  let D1 ≔ RightPair B1 (e1 .to a1) in
  let D2 ≔ rel RightPair B2 (e2 .to a2) in
  let u0 ≔ right_observation A0 B0 e0 Af0 Bf0 w0 a0 in
  let u1 ≔ right_observation A1 B1 e1 Af1 Bf1 w1 a1 in
  let v0
    ≔ right_observation A0 B0 e0 Af0 (forward_transfer A0 B0 e0 Af0)
        (forward_comparison A0 B0 e0 Af0) a0 in
  let v1
    ≔ right_observation A1 B1 e1 Af1 (forward_transfer A1 B1 e1 Af1)
        (forward_comparison A1 B1 e1 Af1) a1 in
  let v2
    ≔ rel right_observation A2 B2 e2 Af2
        (rel forward_transfer A2 B2 e2 Af2)
        (rel forward_comparison A2 B2 e2 Af2) a2 in
  let p0 ≔ right_tuple_path A0 B0 e0 Af0 Bf0 w0 a0 in
  let p1 ≔ right_tuple_path A1 B1 e1 Af1 Bf1 w1 a1 in
  let q0 ≔ right_path_at_image A0 B0 e0 Af0 Bf0 w0 a0 in
  let q1 ≔ right_path_at_image A1 B1 e1 Af1 Bf1 w1 a1 in
  let r0 ≔ right_path A0 B0 e0 Af0 Bf0 w0 (e0 .to a0) in
  let r1 ≔ right_path A1 B1 e1 Af1 Bf1 w1 (e1 .to a1) in
  let h0 ≔ right_image_law A0 B0 e0 Af0 Bf0 w0 a0 in
  let h1 ≔ right_image_law A1 B1 e1 Af1 Bf1 w1 a1 in
  let X ≔ D2 (u0 .fst) (u1 .fst) in
  eq.cat X
    ((right_full_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
        a0 a1 a2) .fst)
    (bridge_back D0 D1 D2 (u0 .fst) (v0 .fst) (u1 .fst) (v1 .fst) q0 q1
       (v2 .fst))
    (right_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
       (e0 .to a0) (e1 .to a1) (e2 .to a2))
    (bridge_back_natural F0 F1 D0 D1 F2 D2 (z ↦ z .fst) (z ↦ z .fst)
       (z ⤇ z .fst) u0 v0 u1 v1 p0 p1 v2)
    (bridge_back_repath D0 D1 D2 (u0 .fst) (v0 .fst) (u1 .fst) (v1 .fst) q0
       r0 q1 r1 (eq.inv (eq D0 (u0 .fst) (v0 .fst)) r0 q0 h0)
       (eq.inv (eq D1 (u1 .fst) (v1 .fst)) r1 q1 h1) (v2 .fst))

def left_image_law (A B : Type) (e : Eqv A B) (Af : isFibrant A)
  (Bf : isFibrant B) (w : FibrancyComparison A B e Af Bf) (a : A)
  : eq
      (eq (LeftPair B (e .to a)) (left_pair B Bf (e .to a))
         (left_pair B (forward_transfer A B e Af) (e .to a)))
      (left_path A B e Af Bf w (e .to a))
      (left_path_at_image A B e Af Bf w a)
  ≔ image_coherence A B (e .to)
      (b ↦
       eq (LeftPair B b) (left_pair B Bf b)
         (left_pair B (forward_transfer A B e Af) b))
      (left_path_at_image A B e Af Bf w) (e .fro (e .to a)) a (e .fro_to a)
      (e .to_fro (e .to a)) (e .to_fro_to a)

def left_full_cross (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1) (a0 : A0) (a1 : A1)
  (a2 : A2 a0 a1)
  : (rel LeftObsFibre A2 B2 e2 Af2 a2)
      (left_observation A0 B0 e0 Af0 Bf0 w0 a0)
      (left_observation A1 B1 e1 Af1 Bf1 w1 a1)
  ≔ bridge_back (LeftObsFibre A0 B0 e0 Af0 a0)
      (LeftObsFibre A1 B1 e1 Af1 a1) (rel LeftObsFibre A2 B2 e2 Af2 a2)
      (left_observation A0 B0 e0 Af0 Bf0 w0 a0)
      (left_observation A0 B0 e0 Af0 (forward_transfer A0 B0 e0 Af0)
         (forward_comparison A0 B0 e0 Af0) a0)
      (left_observation A1 B1 e1 Af1 Bf1 w1 a1)
      (left_observation A1 B1 e1 Af1 (forward_transfer A1 B1 e1 Af1)
         (forward_comparison A1 B1 e1 Af1) a1)
      (left_tuple_path A0 B0 e0 Af0 Bf0 w0 a0)
      (left_tuple_path A1 B1 e1 Af1 Bf1 w1 a1)
      (rel left_observation A2 B2 e2 Af2
         (rel forward_transfer A2 B2 e2 Af2)
         (rel forward_comparison A2 B2 e2 Af2) a2)

def left_cross_coherence (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1) (a0 : A0) (a1 : A1)
  (a2 : A2 a0 a1)
  : eq
      (Br LeftPair B2 (e2 .to a2) (left_pair B0 Bf0 (e0 .to a0))
         (left_pair B1 Bf1 (e1 .to a1)))
      ((left_full_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0
          w1 a0 a1 a2) .fst)
      (left_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
         (e0 .to a0) (e1 .to a1) (e2 .to a2))
  ≔
  let F0 ≔ LeftObsFibre A0 B0 e0 Af0 a0 in
  let F1 ≔ LeftObsFibre A1 B1 e1 Af1 a1 in
  let F2 ≔ rel LeftObsFibre A2 B2 e2 Af2 a2 in
  let D0 ≔ LeftPair B0 (e0 .to a0) in
  let D1 ≔ LeftPair B1 (e1 .to a1) in
  let D2 ≔ rel LeftPair B2 (e2 .to a2) in
  let u0 ≔ left_observation A0 B0 e0 Af0 Bf0 w0 a0 in
  let u1 ≔ left_observation A1 B1 e1 Af1 Bf1 w1 a1 in
  let v0
    ≔ left_observation A0 B0 e0 Af0 (forward_transfer A0 B0 e0 Af0)
        (forward_comparison A0 B0 e0 Af0) a0 in
  let v1
    ≔ left_observation A1 B1 e1 Af1 (forward_transfer A1 B1 e1 Af1)
        (forward_comparison A1 B1 e1 Af1) a1 in
  let v2
    ≔ rel left_observation A2 B2 e2 Af2 (rel forward_transfer A2 B2 e2 Af2)
        (rel forward_comparison A2 B2 e2 Af2) a2 in
  let p0 ≔ left_tuple_path A0 B0 e0 Af0 Bf0 w0 a0 in
  let p1 ≔ left_tuple_path A1 B1 e1 Af1 Bf1 w1 a1 in
  let q0 ≔ left_path_at_image A0 B0 e0 Af0 Bf0 w0 a0 in
  let q1 ≔ left_path_at_image A1 B1 e1 Af1 Bf1 w1 a1 in
  let r0 ≔ left_path A0 B0 e0 Af0 Bf0 w0 (e0 .to a0) in
  let r1 ≔ left_path A1 B1 e1 Af1 Bf1 w1 (e1 .to a1) in
  let h0 ≔ left_image_law A0 B0 e0 Af0 Bf0 w0 a0 in
  let h1 ≔ left_image_law A1 B1 e1 Af1 Bf1 w1 a1 in
  let X ≔ D2 (u0 .fst) (u1 .fst) in
  eq.cat X
    ((left_full_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
        a0 a1 a2) .fst)
    (bridge_back D0 D1 D2 (u0 .fst) (v0 .fst) (u1 .fst) (v1 .fst) q0 q1
       (v2 .fst))
    (left_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
       (e0 .to a0) (e1 .to a1) (e2 .to a2))
    (bridge_back_natural F0 F1 D0 D1 F2 D2 (z ↦ z .fst) (z ↦ z .fst)
       (z ⤇ z .fst) u0 v0 u1 v1 p0 p1 v2)
    (bridge_back_repath D0 D1 D2 (u0 .fst) (v0 .fst) (u1 .fst) (v1 .fst) q0
       r0 q1 r1 (eq.inv (eq D0 (u0 .fst) (v0 .fst)) r0 q0 h0)
       (eq.inv (eq D1 (u1 .fst) (v1 .fst)) r1 q1 h1) (v2 .fst))

{` The local comparison-code component, transported onto the actual
reconstructed target observation rather than a separately chosen one. `}
def RightImageCode (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A)
  (z : RightPair B (e .to a))
  : Type
  ≔ Pair (eq B (e .to ((rel Af) .trr a)) (z .fst))
      (p ↦
       eqd B (b ↦ Br B (e .to a) b) (e .to ((rel Af) .trr a)) (z .fst) p
         ((rel e) .to ((rel Af) .liftr a)) (z .snd))

def right_cross_lift (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1) (a0 : A0) (a1 : A1)
  (a2 : A2 a0 a1)
  : (rel RightImageCode A2 B2 e2 Af2 a2
       (right_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
          (e0 .to a0) (e1 .to a1) (e2 .to a2)))
      ((rel w0) .trr a0, (rel w0) .liftr a0)
      ((rel w1) .trr a1, (rel w1) .liftr a1)
  ≔
  let X
    ≔ Br RightPair B2 (e2 .to a2) (right_pair B0 Bf0 (e0 .to a0))
        (right_pair B1 Bf1 (e1 .to a1)) in
  let P : X → Type
    ≔ z ↦
      (rel RightImageCode A2 B2 e2 Af2 a2 z)
        ((rel w0) .trr a0, (rel w0) .liftr a0)
        ((rel w1) .trr a1, (rel w1) .liftr a1) in
  let u
    ≔ right_full_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
        a0 a1 a2 in
  outer.tr X P (u .fst)
    (right_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
       (e0 .to a0) (e1 .to a1) (e2 .to a2))
    (right_cross_coherence A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1
       w0 w1 a0 a1 a2) (u .snd)

{` The local comparison-code component, transported onto the actual
reconstructed target observation rather than a separately chosen one. `}
def LeftImageCode (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A)
  (z : LeftPair B (e .to a))
  : Type
  ≔ Pair (eq B (e .to ((rel Af) .trl a)) (z .fst))
      (p ↦
       eqd B (b ↦ Br B b (e .to a)) (e .to ((rel Af) .trl a)) (z .fst) p
         ((rel e) .to ((rel Af) .liftl a)) (z .snd))

def left_cross_lift (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1) (a0 : A0) (a1 : A1)
  (a2 : A2 a0 a1)
  : (rel LeftImageCode A2 B2 e2 Af2 a2
       (left_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
          (e0 .to a0) (e1 .to a1) (e2 .to a2)))
      ((rel w0) .trl a0, (rel w0) .liftl a0)
      ((rel w1) .trl a1, (rel w1) .liftl a1)
  ≔
  let X
    ≔ Br LeftPair B2 (e2 .to a2) (left_pair B0 Bf0 (e0 .to a0))
        (left_pair B1 Bf1 (e1 .to a1)) in
  let P : X → Type
    ≔ z ↦
      (rel LeftImageCode A2 B2 e2 Af2 a2 z)
        ((rel w0) .trl a0, (rel w0) .liftl a0)
        ((rel w1) .trl a1, (rel w1) .liftl a1) in
  let u
    ≔ left_full_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
        a0 a1 a2 in
  outer.tr X P (u .fst)
    (left_cross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1
       (e0 .to a0) (e1 .to a1) (e2 .to a2))
    (left_cross_coherence A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0
       w1 a0 a1 a2) (u .snd)
