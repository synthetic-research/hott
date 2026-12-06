import "outer_fragment"
import "hereditary"
import "tree_collision"

def ap (A B : Type) (f : A → B) (a b : A) (p : eq A a b) : eq B (f a) (f b)
  ≔ match p [ rfl. ↦ rfl. ]

def contr_pair_bridge (A0 A1 : Type) (A2 : Br Type A0 A1) (B0 : A0 → Type)
  (B1 : A1 → Type) (B2 : Br ((X ↦ X → Type) : Type → Type) A2 B0 B1)
  (c0 : Contr (Pair A0 B0)) (c1 : Contr (Pair A1 B1))
  (c2 : Br Contr (rel Pair A2 B2) c0 c1) (a0 : A0) (a1 : A1) (b0 : B0 a0)
  (b1 : B1 a1)
  : Contr (Pair (A2 a0 a1) (a2 ↦ B2 a2 b0 b1))
  ≔
  let c
    ≔ contr_bridge (Pair A0 B0) (Pair A1 B1) (rel Pair A2 B2) c0 c1 c2
        (a0, b0) (a1, b1) in
  let D ≔ Pair (A2 a0 a1) (a2 ↦ B2 a2 b0 b1) in
  let E ≔ rel Pair A2 B2 (a0, b0) (a1, b1) in
  let f : E → D ≔ z ↦ (z .fst, z .snd) in
  let g : D → E ≔ z ↦ (z .fst, z .snd) in
  (centre ≔ f (c .centre),
   contract ≔ z ↦ ap E D f (g z) (c .centre) (c .contract (g z)))

def Outer11 (A B : Type) (R : A → B → Type) : Type ≔ sig (
  cr : (a : A) → Contr (Pair B (b ↦ R a b)),
  cl : (b : B) → Contr (Pair A (a ↦ R a b)) )

def outer11_bridge (A0 A1 : Type) (A2 : Br Type A0 A1) (B0 B1 : Type)
  (B2 : Br Type B0 B1) (R0 : A0 → B0 → Type) (R1 : A1 → B1 → Type)
  (R2 : Br ((X Y ↦ X → Y → Type) : (X Y : Type) → Type) A2 B2 R0 R1)
  (e0 : Outer11 A0 B0 R0) (e1 : Outer11 A1 B1 R1)
  (e2 : Br Outer11 A2 B2 R2 e0 e1) (a0 : A0) (b0 : B0) (r0 : R0 a0 b0)
  (a1 : A1) (b1 : B1) (r1 : R1 a1 b1)
  : Outer11 (A2 a0 a1) (B2 b0 b1) (a2 b2 ↦ R2 a2 b2 r0 r1)
  ≔ (
  cr ≔ a2 ↦
    contr_pair_bridge B0 B1 B2 (R0 a0) (R1 a1) (R2 a2) (e0 .cr a0)
      (e1 .cr a1) (e2 .cr a2) b0 b1 r0 r1,
  cl ≔ b2 ↦
    contr_pair_bridge A0 A1 A2 (a ↦ R0 a b0) (a ↦ R1 a b1) (a2 ⤇ R2 a2 b2)
      (e0 .cl b0) (e1 .cl b1) (e2 .cl b2) a0 a1 r0 r1)

def bisim_outer11 (A B : Type) (R : A → B → Type) (e : Outer11 A B R)
  : isBisim A B R
  ≔ [
| .trr ↦ a ↦ e .cr a .centre .fst
| .liftr ↦ a ↦ e .cr a .centre .snd
| .trl ↦ b ↦ e .cl b .centre .fst
| .liftl ↦ b ↦ e .cl b .centre .snd
| .id.p ↦ a0 b0 r0 a1 b1 r1 ↦
    bisim_outer11 (A.2 a0 a1) (B.2 b0 b1) (a2 b2 ↦ R.2 a2 b2 r0 r1)
      (outer11_bridge A.0 A.1 A.2 B.0 B.1 B.2 R.0 R.1 R.2 e.0 e.1 e.2 a0 b0
         r0 a1 b1 r1)]

def singleton_to (A : Type) (a b : A) (p : eq A b a)
  : eq (Pair A (x ↦ eq A x a)) (b, p) (a, rfl.)
  ≔ match p [ rfl. ↦ rfl. ]

def singleton_from (A : Type) (b a : A) (p : eq A b a)
  : eq (Pair A (x ↦ eq A b x)) (a, p) (b, rfl.)
  ≔ match p [ rfl. ↦ rfl. ]

def diagonal11 (A : Type) : Outer11 A A (a b ↦ eq A b a) ≔ (
  cr ≔ a ↦ ((a, rfl.), z ↦ singleton_to A a (z .fst) (z .snd)),
  cl ≔ b ↦ ((b, rfl.), z ↦ singleton_from A b (z .fst) (z .snd)))

def diagonal_bisim (A : Type) : isBisim A A (a b ↦ eq A b a)
  ≔ bisim_outer11 A A (a b ↦ eq A b a) (diagonal11 A)
