import "outer_fragment"
import "dependent_equality"

def Pair (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def Contr (A : Type) : Type ≔ sig (
  centre : A,
  contract : (a : A) → eq A a centre )

def bridge_back (A0 A1 : Type) (A2 : Br Type A0 A1) (a0 c0 : A0)
  (a1 c1 : A1) (p0 : eq A0 a0 c0) (p1 : eq A1 a1 c1) (c2 : A2 c0 c1)
  : A2 a0 a1
  ≔ match p0, p1 [ rfl., rfl. ↦ c2 ]

def bridge_back_eq (A0 A1 : Type) (A2 : Br Type A0 A1) (a0 c0 : A0)
  (a1 c1 : A1) (p0 : eq A0 a0 c0) (p1 : eq A1 a1 c1) (a2 : A2 a0 a1)
  (c2 : A2 c0 c1) (p2 : Br eq A2 a2 c2 p0 p1)
  : eq (A2 a0 a1) a2 (bridge_back A0 A1 A2 a0 c0 a1 c1 p0 p1 c2)
  ≔ match p2 [ rfl. ⤇ rfl. ]

def contr_bridge (A0 A1 : Type) (A2 : Br Type A0 A1) (c0 : Contr A0)
  (c1 : Contr A1) (c2 : Br Contr A2 c0 c1) (a0 : A0) (a1 : A1)
  : Contr (A2 a0 a1)
  ≔ (
  centre ≔
    bridge_back A0 A1 A2 a0 (c0 .centre) a1 (c1 .centre) (c0 .contract a0)
      (c1 .contract a1) (c2 .centre),
  contract ≔ p ↦
    bridge_back_eq A0 A1 A2 a0 (c0 .centre) a1 (c1 .centre)
      (c0 .contract a0) (c1 .contract a1) p (c2 .centre) (c2 .contract p))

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
   contract ≔ z ↦ outer.ap E D f (g z) (c .centre) (c .contract (g z)))

