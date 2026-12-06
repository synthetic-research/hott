import "outer_fragment"
import "dependent_equality"
import "contraction"

def Eqv (A B : Type) : Type ≔ sig (
  to : A → B,
  fro : B → A,
  fro_to : (a : A) → eq A (fro (to a)) a,
  to_fro : (b : B) → eq B (to (fro b)) b,
  to_fro_to : (a : A)
              → eq (eq B (to (fro (to a))) (to a))
                  (outer.ap A B to (fro (to a)) a (fro_to a))
                  (to_fro (to a)) )

def Fibre (A B : Type) (f : A → B) (b : B) : Type
  ≔ Pair A (a ↦ eq B (f a) b)

def graph_pair (A B : Type) (f : A → B) (x y : A) (p : eq A x y)
  : eq (Fibre A B f (f y)) (x, outer.ap A B f x y p) (y, rfl.)
  ≔ match p [ rfl. ↦ rfl. ]

def centre_pair (A B : Type) (f : A → B) (x y : A) (p : eq A x y)
  (q : eq B (f x) (f y))
  (c : eq (eq B (f x) (f y)) (outer.ap A B f x y p) q)
  : eq (Fibre A B f (f y)) (x, q) (y, rfl.)
  ≔ match c [ rfl. ↦ graph_pair A B f x y p ]

def eqv_fibre_proof (A B : Type) (e : Eqv A B) (a : A) (b : B)
  (q : eq B (e .to a) b)
  : eq (Fibre A B (e .to) b) (a, q) (e .fro b, e .to_fro b)
  ≔ match q [
| rfl. ↦
    eq.inv (Fibre A B (e .to) (e .to a))
      (e .fro (e .to a), e .to_fro (e .to a)) (a, rfl.)
      (centre_pair A B (e .to) (e .fro (e .to a)) a (e .fro_to a)
         (e .to_fro (e .to a)) (e .to_fro_to a))]

def eqv_fibre (A B : Type) (e : Eqv A B) (b : B)
  : Contr (Fibre A B (e .to) b)
  ≔ (
  centre ≔ (e .fro b, e .to_fro b),
  contract ≔ z ↦ eqv_fibre_proof A B e (z .fst) b (z .snd))

def cat_left (A : Type) (a b : A) (p : eq A a b)
  : eq (eq A a b) (eq.cat A a a b rfl. p) p
  ≔ match p [ rfl. ↦ rfl. ]

def graph_triangle (A B : Type) (f : A → B) (b : B) (u v : Fibre A B f b)
  (p : eq (Fibre A B f b) u v)
  : eq (eq B (f (u .fst)) b)
      (eq.cat B (f (u .fst)) (f (v .fst)) b
         (outer.ap A B f (u .fst) (v .fst)
            (outer.ap (Fibre A B f b) A (z ↦ z .fst) u v p)) (v .snd))
      (u .snd)
  ≔ match p [ rfl. ↦ cat_left B (f (u .fst)) b (u .snd) ]

def from_fibre (A B : Type) (f : A → B)
  (c : (b : B) → Contr (Fibre A B f b))
  : Eqv A B
  ≔ (
  to ≔ f,
  fro ≔ b ↦ c b .centre .fst,
  fro_to ≔ a ↦
    let F ≔ Fibre A B f (f a) in
    let z ≔ c (f a) .centre in
    let p ≔ eq.inv F (a, rfl.) z (c (f a) .contract (a, rfl.)) in
    outer.ap F A (u ↦ u .fst) z (a, rfl.) p,
  to_fro ≔ b ↦ c b .centre .snd,
  to_fro_to ≔ a ↦
    let F ≔ Fibre A B f (f a) in
    let z ≔ c (f a) .centre in
    let p ≔ eq.inv F (a, rfl.) z (c (f a) .contract (a, rfl.)) in
    graph_triangle A B f (f a) z (a, rfl.) p)

def tr2 (B0 B1 : Type) (B2 : Br Type B0 B1) (x0 y0 : B0) (x1 y1 : B1)
  (p0 : eq B0 x0 y0) (p1 : eq B1 x1 y1) (z : B2 x0 x1)
  : B2 y0 y1
  ≔ match p0, p1 [ rfl., rfl. ↦ z ]

def graph_bridge (B0 B1 : Type) (B2 : Br Type B0 B1) (x0 y0 : B0)
  (x1 y1 : B1) (p0 : eq B0 x0 y0) (p1 : eq B1 x1 y1) (u : B2 x0 x1)
  (v : B2 y0 y1) (p2 : Br eq B2 u v p0 p1)
  : eq (B2 y0 y1) (tr2 B0 B1 B2 x0 y0 x1 y1 p0 p1 u) v
  ≔ match p2 [ rfl. ⤇ rfl. ]

def graph_unbridge (B0 B1 : Type) (B2 : Br Type B0 B1) (x0 y0 : B0)
  (x1 y1 : B1) (p0 : eq B0 x0 y0) (p1 : eq B1 x1 y1) (u : B2 x0 x1)
  (v : B2 y0 y1) (q : eq (B2 y0 y1) (tr2 B0 B1 B2 x0 y0 x1 y1 p0 p1 u) v)
  : Br eq B2 u v p0 p1
  ≔ match p0, p1 [ rfl., rfl. ↦ match q [ rfl. ↦ rfl. ] ]

def graph_round (B0 B1 : Type) (B2 : Br Type B0 B1) (x0 y0 : B0)
  (x1 y1 : B1) (p0 : eq B0 x0 y0) (p1 : eq B1 x1 y1) (u : B2 x0 x1)
  (v : B2 y0 y1) (q : eq (B2 y0 y1) (tr2 B0 B1 B2 x0 y0 x1 y1 p0 p1 u) v)
  : eq (eq (B2 y0 y1) (tr2 B0 B1 B2 x0 y0 x1 y1 p0 p1 u) v)
      (graph_bridge B0 B1 B2 x0 y0 x1 y1 p0 p1 u v
         (graph_unbridge B0 B1 B2 x0 y0 x1 y1 p0 p1 u v q)) q
  ≔ match p0, p1 [ rfl., rfl. ↦ match q [ rfl. ↦ rfl. ] ]

def retract_contr (D E : Type) (f : D → E) (g : E → D)
  (h : (x : E) → eq E (f (g x)) x) (c : Contr D)
  : Contr E
  ≔ (
  centre ≔ f (c .centre),
  contract ≔ x ↦
    eq.cat E x (f (g x)) (f (c .centre)) (eq.inv E (f (g x)) x (h x))
      (outer.ap D E f (g x) (c .centre) (c .contract (g x))))

def pair_graph_round (A : Type) (P Q : A → Type) (f : (a : A) → P a → Q a)
  (g : (a : A) → Q a → P a)
  (h : (a : A) (q : Q a) → eq (Q a) (f a (g a q)) q) (a : A) (q q' : Q a)
  (p : eq (Q a) q q')
  : eq (Pair A Q) (a, q) (a, q')
  ≔ match p [ rfl. ↦ rfl. ]

def bridge_equiv (A0 A1 : Type) (A2 : Br Type A0 A1) (B0 B1 : Type)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (b0 : B0) (b1 : B1)
  : Eqv (A2 (e0 .fro b0) (e1 .fro b1)) (B2 b0 b1)
  ≔
  let a0 ≔ e0 .fro b0 in
  let a1 ≔ e1 .fro b1 in
  let p0 ≔ e0 .to_fro b0 in
  let p1 ≔ e1 .to_fro b1 in
  let X ≔ A2 a0 a1 in
  let Y ≔ B2 b0 b1 in
  let f : X → Y
    ≔ u ↦ tr2 B0 B1 B2 (e0 .to a0) b0 (e1 .to a1) b1 p0 p1 (e2 .to u) in
  from_fibre X Y f
    (v ↦
     let P : X → Type ≔ u ↦ Br eq B2 (e2 .to u) v p0 p1 in
     let Q : X → Type ≔ u ↦ eq Y (f u) v in
     let D ≔ Pair X P in
     let E ≔ Fibre X Y f v in
     let F : (u : X) → P u → Q u
       ≔ u ↦
         graph_bridge B0 B1 B2 (e0 .to a0) b0 (e1 .to a1) b1 p0 p1
           (e2 .to u) v in
     let G : (u : X) → Q u → P u
       ≔ u ↦
         graph_unbridge B0 B1 B2 (e0 .to a0) b0 (e1 .to a1) b1 p0 p1
           (e2 .to u) v in
     let H : (u : X) (q : Q u) → eq (Q u) (F u (G u q)) q
       ≔ u ↦
         graph_round B0 B1 B2 (e0 .to a0) b0 (e1 .to a1) b1 p0 p1
           (e2 .to u) v in
     retract_contr D E (z ↦ (z .fst, F (z .fst) (z .snd)))
       (z ↦ (z .fst, G (z .fst) (z .snd)))
       (z ↦
        pair_graph_round X P Q F G H (z .fst)
          (F (z .fst) (G (z .fst) (z .snd))) (z .snd) (H (z .fst) (z .snd)))
       (contr_pair_bridge A0 A1 A2 (a ↦ eq B0 (e0 .to a) b0)
          (a ↦ eq B1 (e1 .to a) b1) (a ⤇ Br eq B2 (e2 .to a) v)
          (eqv_fibre A0 B0 e0 b0) (eqv_fibre A1 B1 e1 b1)
          (rel eqv_fibre A2 B2 e2 v) a0 a1 p0 p1))
