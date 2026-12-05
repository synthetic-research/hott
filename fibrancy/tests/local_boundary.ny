import "outer_fragment"
import "local"
import "contraction"
import "bridge_iso"
import "transfer"
import "observations"

{` Right and left observation fibres on a degenerate fibrancy bridge. `}
def rightFibre (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A) : Type ≔
  ObsFibre B (b ↦ Br B (e .to a) b) (e .to ((rel Af) .trr a))
    ((rel e) .to ((rel Af) .liftr a))
def rightContr (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A)
  : Contr (rightFibre A B e Af a) ≔
  localRight A A B B (rel A) (rel B) e e (rel e) Af Af (rel Af) a

def rightActual (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  (w : FibIso A B e Af Bf) (a : A) : rightFibre A B e Af a ≔
  (((rel Bf) .trr (e .to a),(rel Bf) .liftr (e .to a)),((rel w) .trr a,(rel w) .liftr a))

def rightSquare (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : Contr ((rel rightFibre A2 B2 e2 Af2 a2)
      (rightActual A0 B0 e0 Af0 Bf0 w0 a0) (rightActual A1 B1 e1 Af1 Bf1 w1 a1))
  ≔ contrBridge (rightFibre A0 B0 e0 Af0 a0) (rightFibre A1 B1 e1 Af1 a1)
    (rel rightFibre A2 B2 e2 Af2 a2)
    (rightContr A0 B0 e0 Af0 a0) (rightContr A1 B1 e1 Af1 a1)
    (rel rightContr A2 B2 e2 Af2 a2)
    (rightActual A0 B0 e0 Af0 Bf0 w0 a0) (rightActual A1 B1 e1 Af1 Bf1 w1 a1)

{` The analogous left observation. `}
def leftFibre (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A) : Type ≔
  ObsFibre B (b ↦ Br B b (e .to a)) (e .to ((rel Af) .trl a))
    ((rel e) .to ((rel Af) .liftl a))
def leftContr (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A)
  : Contr (leftFibre A B e Af a) ≔
  localLeft A A B B (rel A) (rel B) e e (rel e) Af Af (rel Af) a

def leftActual (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  (w : FibIso A B e Af Bf) (a : A) : leftFibre A B e Af a ≔
  (((rel Bf) .trl (e .to a),(rel Bf) .liftl (e .to a)),((rel w) .trl a,(rel w) .liftl a))

def leftSquare (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : Contr ((rel leftFibre A2 B2 e2 Af2 a2)
      (leftActual A0 B0 e0 Af0 Bf0 w0 a0) (leftActual A1 B1 e1 Af1 Bf1 w1 a1))
  ≔ contrBridge (leftFibre A0 B0 e0 Af0 a0) (leftFibre A1 B1 e1 Af1 a1)
    (rel leftFibre A2 B2 e2 Af2 a2)
    (leftContr A0 B0 e0 Af0 a0) (leftContr A1 B1 e1 Af1 a1)
    (rel leftContr A2 B2 e2 Af2 a2)
    (leftActual A0 B0 e0 Af0 Bf0 w0 a0) (leftActual A1 B1 e1 Af1 Bf1 w1 a1)

{` At a fixed input, compare the *whole* target observation to the
   canonical transferred observation, using paths of the ObsFibre. `}
def RightPair (B : Type) (b : B) : Type ≔ Pair B (y ↦ Br B b y)
def LeftPair (B : Type) (b : B) : Type ≔ Pair B (y ↦ Br B y b)
def rightPair (B : Type) (Bf : isFibrant B) (b : B) : RightPair B b ≔
  ((rel Bf) .trr b,(rel Bf) .liftr b)
def leftPair (B : Type) (Bf : isFibrant B) (b : B) : LeftPair B b ≔
  ((rel Bf) .trl b,(rel Bf) .liftl b)

def rightTuplePath (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  (w : FibIso A B e Af Bf) (a : A)
  : eq (rightFibre A B e Af a) (rightActual A B e Af Bf w a)
      (rightActual A B e Af (transfer A B e Af) (transferCompare A B e Af) a)
  ≔ let F ≔ rightFibre A B e Af a in
    let c ≔ rightContr A B e Af a in
    let u ≔ rightActual A B e Af Bf w a in
    let v ≔ rightActual A B e Af (transfer A B e Af) (transferCompare A B e Af) a in
    eq.cat F u (c .centre) v (c .contract u) (eq.inv F v (c .centre) (c .contract v))

def rightPathAtImage (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  (w : FibIso A B e Af Bf) (a : A)
  : eq (RightPair B (e .to a)) (rightPair B Bf (e .to a))
      (rightPair B (transfer A B e Af) (e .to a))
  ≔ outer.ap (rightFibre A B e Af a) (RightPair B (e .to a)) (z ↦ z .fst)
      (rightActual A B e Af Bf w a)
      (rightActual A B e Af (transfer A B e Af) (transferCompare A B e Af) a)
      (rightTuplePath A B e Af Bf w a)

def leftTuplePath (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  (w : FibIso A B e Af Bf) (a : A)
  : eq (leftFibre A B e Af a) (leftActual A B e Af Bf w a)
      (leftActual A B e Af (transfer A B e Af) (transferCompare A B e Af) a)
  ≔ let F ≔ leftFibre A B e Af a in
    let c ≔ leftContr A B e Af a in
    let u ≔ leftActual A B e Af Bf w a in
    let v ≔ leftActual A B e Af (transfer A B e Af) (transferCompare A B e Af) a in
    eq.cat F u (c .centre) v (c .contract u) (eq.inv F v (c .centre) (c .contract v))

def leftPathAtImage (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  (w : FibIso A B e Af Bf) (a : A)
  : eq (LeftPair B (e .to a)) (leftPair B Bf (e .to a))
      (leftPair B (transfer A B e Af) (e .to a))
  ≔ outer.ap (leftFibre A B e Af a) (LeftPair B (e .to a)) (z ↦ z .fst)
      (leftActual A B e Af Bf w a)
      (leftActual A B e Af (transfer A B e Af) (transferCompare A B e Af) a)
      (leftTuplePath A B e Af Bf w a)

def rightPath (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  (w : FibIso A B e Af Bf) (b : B)
  : eq (RightPair B b) (rightPair B Bf b) (rightPair B (transfer A B e Af) b)
  ≔ outer.tr B (b ↦ eq (RightPair B b) (rightPair B Bf b) (rightPair B (transfer A B e Af) b))
      (e .to (e .fro b)) b (e .to_fro b) (rightPathAtImage A B e Af Bf w (e .fro b))

def leftPath (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  (w : FibIso A B e Af Bf) (b : B)
  : eq (LeftPair B b) (leftPair B Bf b) (leftPair B (transfer A B e Af) b)
  ≔ outer.tr B (b ↦ eq (LeftPair B b) (leftPair B Bf b) (leftPair B (transfer A B e Af) b))
      (e .to (e .fro b)) b (e .to_fro b) (leftPathAtImage A B e Af Bf w (e .fro b))

{` Direct, arbitrary-boundary higher observations in the dimension
   transverse to the supplied fibrancy bridge. The boundary correction
   is on two local dependent pairs, not on whole fibrancy structures. `}
def rightCross (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (b0 : B0) (b1 : B1) (b2 : B2 b0 b1)
  : Br RightPair B2 b2 (rightPair B0 Bf0 b0) (rightPair B1 Bf1 b1)
  ≔ bridge_back (RightPair B0 b0) (RightPair B1 b1) (rel RightPair B2 b2)
    (rightPair B0 Bf0 b0) (rightPair B0 (transfer A0 B0 e0 Af0) b0)
    (rightPair B1 Bf1 b1) (rightPair B1 (transfer A1 B1 e1 Af1) b1)
    (rightPath A0 B0 e0 Af0 Bf0 w0 b0) (rightPath A1 B1 e1 Af1 Bf1 w1 b1)
    (rel rightPair B2 (rel transfer A2 B2 e2 Af2) b2)

def leftCross (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (b0 : B0) (b1 : B1) (b2 : B2 b0 b1)
  : Br LeftPair B2 b2 (leftPair B0 Bf0 b0) (leftPair B1 Bf1 b1)
  ≔ bridge_back (LeftPair B0 b0) (LeftPair B1 b1) (rel LeftPair B2 b2)
    (leftPair B0 Bf0 b0) (leftPair B0 (transfer A0 B0 e0 Af0) b0)
    (leftPair B1 Bf1 b1) (leftPair B1 (transfer A1 B1 e1 Af1) b1)
    (leftPath A0 B0 e0 Af0 Bf0 w0 b0) (leftPath A1 B1 e1 Af1 Bf1 w1 b1)
    (rel leftPair B2 (rel transfer A2 B2 e2 Af2) b2)

{` Extension of a dependent section across a coherent equivalence agrees
   with that section on image points. This uses the triangle, not UIP. `}
def imageCoherence (A B : Type) (f : A → B) (P : B → Type) (H : (a : A) → P (f a))
  (a' a : A) (p : eq A a' a) (q : eq B (f a') (f a))
  (h : eq (eq B (f a') (f a)) (outer.ap A B f a' a p) q)
  : eq (P (f a)) (outer.tr B P (f a') (f a) q (H a')) (H a)
  ≔ match h,p [ rfl.,rfl. ↦ rfl. ]

def bridgeBackNatural (F0 F1 D0 D1 : Type) (F2 : Br Type F0 F1) (D2 : Br Type D0 D1)
  (h0 : F0 → D0) (h1 : F1 → D1)
  (h2 : Br ((X Y ↦ X → Y) : (X Y : Type) → Type) F2 D2 h0 h1)
  (u0 v0 : F0) (u1 v1 : F1) (p0 : eq F0 u0 v0) (p1 : eq F1 u1 v1) (v2 : F2 v0 v1)
  : eq (D2 (h0 u0) (h1 u1))
    (h2 (bridge_back F0 F1 F2 u0 v0 u1 v1 p0 p1 v2))
    (bridge_back D0 D1 D2 (h0 u0) (h0 v0) (h1 u1) (h1 v1)
      (outer.ap F0 D0 h0 u0 v0 p0) (outer.ap F1 D1 h1 u1 v1 p1) (h2 v2))
  ≔ match p0,p1 [ rfl.,rfl. ↦ rfl. ]

def bridgeBackRepath (D0 D1 : Type) (D2 : Br Type D0 D1)
  (u0 v0 : D0) (u1 v1 : D1) (p0 q0 : eq D0 u0 v0) (p1 q1 : eq D1 u1 v1)
  (h0 : eq (eq D0 u0 v0) p0 q0) (h1 : eq (eq D1 u1 v1) p1 q1) (v2 : D2 v0 v1)
  : eq (D2 u0 u1) (bridge_back D0 D1 D2 u0 v0 u1 v1 p0 p1 v2)
      (bridge_back D0 D1 D2 u0 v0 u1 v1 q0 q1 v2)
  ≔ match h0,h1 [ rfl.,rfl. ↦ rfl. ]

def rightImageLaw (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  (w : FibIso A B e Af Bf) (a : A)
  : eq (eq (RightPair B (e .to a)) (rightPair B Bf (e .to a)) (rightPair B (transfer A B e Af) (e .to a)))
    (rightPath A B e Af Bf w (e .to a)) (rightPathAtImage A B e Af Bf w a)
  ≔ imageCoherence A B (e .to)
    (b ↦ eq (RightPair B b) (rightPair B Bf b) (rightPair B (transfer A B e Af) b))
    (rightPathAtImage A B e Af Bf w) (e .fro (e .to a)) a (e .fro_to a)
    (e .to_fro (e .to a)) (e .to_fro_to a)

def rightFullCross (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : (rel rightFibre A2 B2 e2 Af2 a2)
      (rightActual A0 B0 e0 Af0 Bf0 w0 a0) (rightActual A1 B1 e1 Af1 Bf1 w1 a1)
  ≔ bridge_back (rightFibre A0 B0 e0 Af0 a0) (rightFibre A1 B1 e1 Af1 a1)
      (rel rightFibre A2 B2 e2 Af2 a2)
      (rightActual A0 B0 e0 Af0 Bf0 w0 a0)
      (rightActual A0 B0 e0 Af0 (transfer A0 B0 e0 Af0) (transferCompare A0 B0 e0 Af0) a0)
      (rightActual A1 B1 e1 Af1 Bf1 w1 a1)
      (rightActual A1 B1 e1 Af1 (transfer A1 B1 e1 Af1) (transferCompare A1 B1 e1 Af1) a1)
      (rightTuplePath A0 B0 e0 Af0 Bf0 w0 a0) (rightTuplePath A1 B1 e1 Af1 Bf1 w1 a1)
      (rel rightActual A2 B2 e2 Af2 (rel transfer A2 B2 e2 Af2) (rel transferCompare A2 B2 e2 Af2) a2)

def rightCrossCoherence (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : eq (Br RightPair B2 (e2 .to a2) (rightPair B0 Bf0 (e0 .to a0)) (rightPair B1 Bf1 (e1 .to a1)))
    ((rightFullCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 a0 a1 a2) .fst)
    (rightCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 (e0 .to a0) (e1 .to a1) (e2 .to a2))
  ≔ let F0 ≔ rightFibre A0 B0 e0 Af0 a0 in
    let F1 ≔ rightFibre A1 B1 e1 Af1 a1 in
    let F2 ≔ rel rightFibre A2 B2 e2 Af2 a2 in
    let D0 ≔ RightPair B0 (e0 .to a0) in
    let D1 ≔ RightPair B1 (e1 .to a1) in
    let D2 ≔ rel RightPair B2 (e2 .to a2) in
    let u0 ≔ rightActual A0 B0 e0 Af0 Bf0 w0 a0 in
    let u1 ≔ rightActual A1 B1 e1 Af1 Bf1 w1 a1 in
    let v0 ≔ rightActual A0 B0 e0 Af0 (transfer A0 B0 e0 Af0) (transferCompare A0 B0 e0 Af0) a0 in
    let v1 ≔ rightActual A1 B1 e1 Af1 (transfer A1 B1 e1 Af1) (transferCompare A1 B1 e1 Af1) a1 in
    let v2 ≔ rel rightActual A2 B2 e2 Af2 (rel transfer A2 B2 e2 Af2) (rel transferCompare A2 B2 e2 Af2) a2 in
    let p0 ≔ rightTuplePath A0 B0 e0 Af0 Bf0 w0 a0 in
    let p1 ≔ rightTuplePath A1 B1 e1 Af1 Bf1 w1 a1 in
    let q0 ≔ rightPathAtImage A0 B0 e0 Af0 Bf0 w0 a0 in
    let q1 ≔ rightPathAtImage A1 B1 e1 Af1 Bf1 w1 a1 in
    let r0 ≔ rightPath A0 B0 e0 Af0 Bf0 w0 (e0 .to a0) in
    let r1 ≔ rightPath A1 B1 e1 Af1 Bf1 w1 (e1 .to a1) in
    let h0 ≔ rightImageLaw A0 B0 e0 Af0 Bf0 w0 a0 in
    let h1 ≔ rightImageLaw A1 B1 e1 Af1 Bf1 w1 a1 in
    let X ≔ D2 (u0 .fst) (u1 .fst) in
    eq.cat X
      ((rightFullCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 a0 a1 a2) .fst)
      (bridge_back D0 D1 D2 (u0 .fst) (v0 .fst) (u1 .fst) (v1 .fst) q0 q1 (v2 .fst))
      (rightCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 (e0 .to a0) (e1 .to a1) (e2 .to a2))
      (bridgeBackNatural F0 F1 D0 D1 F2 D2 (z ↦ z .fst) (z ↦ z .fst) (z ⤇ z .fst) u0 v0 u1 v1 p0 p1 v2)
      (bridgeBackRepath D0 D1 D2 (u0 .fst) (v0 .fst) (u1 .fst) (v1 .fst) q0 r0 q1 r1
        (eq.inv (eq D0 (u0 .fst) (v0 .fst)) r0 q0 h0)
        (eq.inv (eq D1 (u1 .fst) (v1 .fst)) r1 q1 h1) (v2 .fst))

def leftImageLaw (A B : Type) (e : Eqv A B) (Af : isFibrant A) (Bf : isFibrant B)
  (w : FibIso A B e Af Bf) (a : A)
  : eq (eq (LeftPair B (e .to a)) (leftPair B Bf (e .to a)) (leftPair B (transfer A B e Af) (e .to a)))
    (leftPath A B e Af Bf w (e .to a)) (leftPathAtImage A B e Af Bf w a)
  ≔ imageCoherence A B (e .to)
    (b ↦ eq (LeftPair B b) (leftPair B Bf b) (leftPair B (transfer A B e Af) b))
    (leftPathAtImage A B e Af Bf w) (e .fro (e .to a)) a (e .fro_to a)
    (e .to_fro (e .to a)) (e .to_fro_to a)

def leftFullCross (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : (rel leftFibre A2 B2 e2 Af2 a2)
      (leftActual A0 B0 e0 Af0 Bf0 w0 a0) (leftActual A1 B1 e1 Af1 Bf1 w1 a1)
  ≔ bridge_back (leftFibre A0 B0 e0 Af0 a0) (leftFibre A1 B1 e1 Af1 a1)
      (rel leftFibre A2 B2 e2 Af2 a2)
      (leftActual A0 B0 e0 Af0 Bf0 w0 a0)
      (leftActual A0 B0 e0 Af0 (transfer A0 B0 e0 Af0) (transferCompare A0 B0 e0 Af0) a0)
      (leftActual A1 B1 e1 Af1 Bf1 w1 a1)
      (leftActual A1 B1 e1 Af1 (transfer A1 B1 e1 Af1) (transferCompare A1 B1 e1 Af1) a1)
      (leftTuplePath A0 B0 e0 Af0 Bf0 w0 a0) (leftTuplePath A1 B1 e1 Af1 Bf1 w1 a1)
      (rel leftActual A2 B2 e2 Af2 (rel transfer A2 B2 e2 Af2) (rel transferCompare A2 B2 e2 Af2) a2)

def leftCrossCoherence (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : eq (Br LeftPair B2 (e2 .to a2) (leftPair B0 Bf0 (e0 .to a0)) (leftPair B1 Bf1 (e1 .to a1)))
    ((leftFullCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 a0 a1 a2) .fst)
    (leftCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 (e0 .to a0) (e1 .to a1) (e2 .to a2))
  ≔ let F0 ≔ leftFibre A0 B0 e0 Af0 a0 in
    let F1 ≔ leftFibre A1 B1 e1 Af1 a1 in
    let F2 ≔ rel leftFibre A2 B2 e2 Af2 a2 in
    let D0 ≔ LeftPair B0 (e0 .to a0) in
    let D1 ≔ LeftPair B1 (e1 .to a1) in
    let D2 ≔ rel LeftPair B2 (e2 .to a2) in
    let u0 ≔ leftActual A0 B0 e0 Af0 Bf0 w0 a0 in
    let u1 ≔ leftActual A1 B1 e1 Af1 Bf1 w1 a1 in
    let v0 ≔ leftActual A0 B0 e0 Af0 (transfer A0 B0 e0 Af0) (transferCompare A0 B0 e0 Af0) a0 in
    let v1 ≔ leftActual A1 B1 e1 Af1 (transfer A1 B1 e1 Af1) (transferCompare A1 B1 e1 Af1) a1 in
    let v2 ≔ rel leftActual A2 B2 e2 Af2 (rel transfer A2 B2 e2 Af2) (rel transferCompare A2 B2 e2 Af2) a2 in
    let p0 ≔ leftTuplePath A0 B0 e0 Af0 Bf0 w0 a0 in
    let p1 ≔ leftTuplePath A1 B1 e1 Af1 Bf1 w1 a1 in
    let q0 ≔ leftPathAtImage A0 B0 e0 Af0 Bf0 w0 a0 in
    let q1 ≔ leftPathAtImage A1 B1 e1 Af1 Bf1 w1 a1 in
    let r0 ≔ leftPath A0 B0 e0 Af0 Bf0 w0 (e0 .to a0) in
    let r1 ≔ leftPath A1 B1 e1 Af1 Bf1 w1 (e1 .to a1) in
    let h0 ≔ leftImageLaw A0 B0 e0 Af0 Bf0 w0 a0 in
    let h1 ≔ leftImageLaw A1 B1 e1 Af1 Bf1 w1 a1 in
    let X ≔ D2 (u0 .fst) (u1 .fst) in
    eq.cat X
      ((leftFullCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 a0 a1 a2) .fst)
      (bridge_back D0 D1 D2 (u0 .fst) (v0 .fst) (u1 .fst) (v1 .fst) q0 q1 (v2 .fst))
      (leftCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 (e0 .to a0) (e1 .to a1) (e2 .to a2))
      (bridgeBackNatural F0 F1 D0 D1 F2 D2 (z ↦ z .fst) (z ↦ z .fst) (z ⤇ z .fst) u0 v0 u1 v1 p0 p1 v2)
      (bridgeBackRepath D0 D1 D2 (u0 .fst) (v0 .fst) (u1 .fst) (v1 .fst) q0 r0 q1 r1
        (eq.inv (eq D0 (u0 .fst) (v0 .fst)) r0 q0 h0)
        (eq.inv (eq D1 (u1 .fst) (v1 .fst)) r1 q1 h1) (v2 .fst))

{` The local comparison-code component, transported onto the actual
   reconstructed target observation rather than a separately chosen one. `}
def rightCode (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A)
  (z : RightPair B (e .to a)) : Type ≔
  Pair (eq B (e .to ((rel Af) .trr a)) (z .fst))
    (p ↦ eqd B (b ↦ Br B (e .to a) b) (e .to ((rel Af) .trr a)) (z .fst) p ((rel e) .to ((rel Af) .liftr a)) (z .snd))

def rightCrossLift (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : (rel rightCode A2 B2 e2 Af2 a2
      (rightCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 (e0 .to a0) (e1 .to a1) (e2 .to a2)))
      ((rel w0) .trr a0,(rel w0) .liftr a0)
      ((rel w1) .trr a1,(rel w1) .liftr a1)
  ≔ let X ≔ Br RightPair B2 (e2 .to a2) (rightPair B0 Bf0 (e0 .to a0)) (rightPair B1 Bf1 (e1 .to a1)) in
    let P : X → Type ≔ z ↦ (rel rightCode A2 B2 e2 Af2 a2 z)
        ((rel w0) .trr a0,(rel w0) .liftr a0) ((rel w1) .trr a1,(rel w1) .liftr a1) in
    let u ≔ rightFullCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 a0 a1 a2 in
    outer.tr X P (u .fst)
      (rightCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 (e0 .to a0) (e1 .to a1) (e2 .to a2))
      (rightCrossCoherence A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 a0 a1 a2) (u .snd)

{` The local comparison-code component, transported onto the actual
   reconstructed target observation rather than a separately chosen one. `}
def leftCode (A B : Type) (e : Eqv A B) (Af : isFibrant A) (a : A)
  (z : LeftPair B (e .to a)) : Type ≔
  Pair (eq B (e .to ((rel Af) .trl a)) (z .fst))
    (p ↦ eqd B (b ↦ Br B b (e .to a)) (e .to ((rel Af) .trl a)) (z .fst) p ((rel e) .to ((rel Af) .liftl a)) (z .snd))

def leftCrossLift (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : (rel leftCode A2 B2 e2 Af2 a2
      (leftCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 (e0 .to a0) (e1 .to a1) (e2 .to a2)))
      ((rel w0) .trl a0,(rel w0) .liftl a0)
      ((rel w1) .trl a1,(rel w1) .liftl a1)
  ≔ let X ≔ Br LeftPair B2 (e2 .to a2) (leftPair B0 Bf0 (e0 .to a0)) (leftPair B1 Bf1 (e1 .to a1)) in
    let P : X → Type ≔ z ↦ (rel leftCode A2 B2 e2 Af2 a2 z)
        ((rel w0) .trl a0,(rel w0) .liftl a0) ((rel w1) .trl a1,(rel w1) .liftl a1) in
    let u ≔ leftFullCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 a0 a1 a2 in
    outer.tr X P (u .fst)
      (leftCross A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 (e0 .to a0) (e1 .to a1) (e2 .to a2))
      (leftCrossCoherence A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 Bf0 Bf1 w0 w1 a0 a1 a2) (u .snd)
