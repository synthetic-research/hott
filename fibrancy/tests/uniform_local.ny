import "outer_fragment"
import "local"
import "contraction"
import "bridge_iso"
import "generic_local"
import "reverse_obs"

def pairCode (X : Type) (P : X → Type) (u v : Pair X P) : Type ≔
  Pair (eq X (u .fst) (v .fst)) (p ↦ eqd X P (u .fst) (v .fst) p (u .snd) (v .snd))

def pairEncode (X : Type) (P : X → Type) (u v : Pair X P) (p : eq (Pair X P) u v)
  : pairCode X P u v ≔ match p [ rfl. ↦ (rfl.,rfl.) ]

def pairDecodeAt (X : Type) (P : X → Type) (x y : X) (u : P x) (v : P y) (p : eq X x y)
  (q : eqd X P x y p u v) : eq (Pair X P) (x,u) (y,v)
  ≔ match p,q [ rfl.,rfl. ↦ rfl. ]

def pairDecode (X : Type) (P : X → Type) (u v : Pair X P) (p : eq X (u .fst) (v .fst))
  (q : eqd X P (u .fst) (v .fst) p (u .snd) (v .snd)) : eq (Pair X P) u v
  ≔ pairDecodeAt X P (u .fst) (v .fst) (u .snd) (v .snd) p q

def pairRound (X : Type) (P : X → Type) (u v : Pair X P) (p : eq (Pair X P) u v)
  : eq (eq (Pair X P) u v) (pairDecode X P u v (pairEncode X P u v p .fst) (pairEncode X P u v p .snd)) p
  ≔ match p [ rfl. ↦ rfl. ]

def fibreRound (D X : Type) (P : X → Type) (f : D → Pair X P) (v : Pair X P) (z : Fibre D (Pair X P) f v)
  : eq (Fibre D (Pair X P) f v) (z .fst,pairDecode X P (f (z .fst)) v (pairEncode X P (f (z .fst)) v (z .snd) .fst) (pairEncode X P (f (z .fst)) v (z .snd) .snd)) z
  ≔ outer.ap (eq (Pair X P) (f (z .fst)) v) (Fibre D (Pair X P) f v) (p ↦ (z .fst,p))
    (pairDecode X P (f (z .fst)) v (pairEncode X P (f (z .fst)) v (z .snd) .fst) (pairEncode X P (f (z .fst)) v (z .snd) .snd)) (z .snd)
    (pairRound X P (f (z .fst)) v (z .snd))

{` A dependent sum of equivalences, with a specified forward map. `}
def sigmaEqv (X Y : Type) (P : X → Type) (Q : Y → Type) (e : Eqv X Y)
  (F : (x : X) → Eqv (P x) (Q (e .to x))) : Eqv (Pair X P) (Pair Y Q)
  ≔ let D ≔ Pair X P in let E ≔ Pair Y Q in
    let f : D → E ≔ z ↦ (e .to (z .fst), F (z .fst) .to (z .snd)) in
    fromFibre D E f (v ↦
      let R ≔ ReverseFibre X Y P Q e F (v .fst) (v .snd) in
      let S ≔ Fibre D E f v in
      retractContr R S
        (z ↦ (z .fst, pairDecode Y Q (f (z .fst)) v (z .snd .fst) (z .snd .snd)))
        (z ↦ (z .fst, pairEncode Y Q (f (z .fst)) v (z .snd)))
        (fibreRound D Y Q f v)
        (reverseFibreContr X Y P Q e F (v .fst) (v .snd)))

def Inputs (A0 A1 : Type) (A2 : Br Type A0 A1) : Type ≔
  Pair (Pair A0 (a ↦ A1)) (z ↦ A2 (z .fst) (z .snd))

def inputEqv (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  : Eqv (Inputs A0 A1 A2) (Inputs B0 B1 B2)
  ≔ sigmaEqv (Pair A0 (a ↦ A1)) (Pair B0 (b ↦ B1))
    (z ↦ A2 (z .fst) (z .snd)) (z ↦ B2 (z .fst) (z .snd))
    (sigmaEqv A0 B0 (a ↦ A1) (b ↦ B1) e0 (a ↦ e1))
    (z ↦ pointEqv A0 A1 B0 B1 A2 B2 e0 e1 e2 (z .fst) (z .snd))

def bridgeSpec (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1) (v0 : Actual s0) (v1 : Actual s1) : LocalSpec ≔ (
  A ≔ Inputs (s0 .A) (s1 .A) (s2 .A),
  B ≔ Inputs (s0 .B) (s1 .B) (s2 .B),
  e ≔ inputEqv (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e) (s1 .e) (s2 .e),
  O ≔ b ↦ s2 .O (b .snd) (v0 .obs (b .fst .fst)) (v1 .obs (b .fst .snd)),
  Code ≔ a z ↦ s2 .Code (a .snd) z (v0 .wit (a .fst .fst)) (v1 .wit (a .fst .snd)),
  c ≔ a ↦ contrPairBridge
    (s0 .O (s0 .e .to (a .fst .fst))) (s1 .O (s1 .e .to (a .fst .snd))) (s2 .O (s2 .e .to (a .snd)))
    (s0 .Code (a .fst .fst)) (s1 .Code (a .fst .snd)) (s2 .Code (a .snd))
    (s0 .c (a .fst .fst)) (s1 .c (a .fst .snd)) (s2 .c (a .snd))
    (v0 .obs (s0 .e .to (a .fst .fst))) (v1 .obs (s1 .e .to (a .fst .snd))) (v0 .wit (a .fst .fst)) (v1 .wit (a .fst .snd)),
  selected ≔ b ↦ localCross s0 s1 s2 v0 v1 (b .fst .fst) (b .fst .snd) (b .snd),
  witness ≔ a ↦ localCrossLift s0 s1 s2 v0 v1 (a .fst .fst) (a .fst .snd) (a .snd))

def packActual (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1) (v0 : Actual s0) (v1 : Actual s1)
  (v2 : Br Actual s2 v0 v1) : Actual (bridgeSpec s0 s1 s2 v0 v1) ≔ (
    obs ≔ b ↦ v2 .obs (b .snd),
    wit ≔ a ↦ v2 .wit (a .snd))

def unpackActual (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1) (v0 : Actual s0) (v1 : Actual s1)
  (u : Actual (bridgeSpec s0 s1 s2 v0 v1)) : Br Actual s2 v0 v1 ≔ (
    obs ≔ b ⤇ u .obs ((b.0,b.1),b.2),
    wit ≔ a ⤇ u .wit ((a.0,a.1),a.2))

def actualBridgeEqv (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1) (v0 : Actual s0) (v1 : Actual s1)
  : Eqv (Actual (bridgeSpec s0 s1 s2 v0 v1)) (Br Actual s2 v0 v1) ≔ (
    to ≔ unpackActual s0 s1 s2 v0 v1, fro ≔ packActual s0 s1 s2 v0 v1,
    fro_to ≔ u ↦ rfl., to_fro ≔ v ↦ rfl., to_fro_to ≔ u ↦ rfl.)

{` Compose equivalences without any extensionality. `}
def composeEqv (A B C : Type) (e : Eqv A B) (d : Eqv B C) : Eqv A C
  ≔ let f : A → C ≔ a ↦ d .to (e .to a) in
    fromFibre A C f (c ↦
      let X ≔ Fibre B C (d .to) c in
      let P : X → Type ≔ z ↦ Fibre A B (e .to) (z .fst) in
      let Y ≔ Pair X P in let Z ≔ Fibre A C f c in
      retractContr Y Z
        (z ↦ (z .snd .fst,eq.cat C (f (z .snd .fst)) (d .to (z .fst .fst)) c
          (outer.ap B C (d .to) (e .to (z .snd .fst)) (z .fst .fst) (z .snd .snd)) (z .fst .snd)))
        (z ↦ ((e .to (z .fst),z .snd),(z .fst,rfl.)))
        (z ↦ outer.ap (eq C (f (z .fst)) c) Z (p ↦ (z .fst,p))
          (eq.cat C (f (z .fst)) (f (z .fst)) c rfl. (z .snd)) (z .snd)
          (cat_left C (f (z .fst)) c (z .snd)))
        (sigmaContr X P (eqvFibre B C d c) (z ↦ eqvFibre A B e (z .fst))))

def Total (A : Type) : Type ≔ codata [
| x .centre : A
| x .id.p : (a0 : A.0) (a1 : A.1) → Total (A.2 a0 a1) ]

def selectedActual (s : LocalSpec) : Actual s ≔ (obs ≔ s .selected, wit ≔ s .witness)

{` Keep the outer equivalence in the corecursive state rather than apply
   a transport to the result of the recursive call. `}
def totalActualOver (s : LocalSpec) (X : Type) (e : Eqv (Actual s) X) : Total X ≔ [
| .centre ↦ e .to (selectedActual s)
| .id.p ↦ x0 x1 ↦ totalActualOver
    (bridgeSpec s.0 s.1 s.2 (e.0 .fro x0) (e.1 .fro x1))
    (X.2 x0 x1)
    (composeEqv
      (Actual (bridgeSpec s.0 s.1 s.2 (e.0 .fro x0) (e.1 .fro x1)))
      (Br Actual s.2 (e.0 .fro x0) (e.1 .fro x1))
      (X.2 x0 x1)
      (actualBridgeEqv s.0 s.1 s.2 (e.0 .fro x0) (e.1 .fro x1))
      (next (Actual s.0) (Actual s.1) (rel Actual s.2) X.0 X.1 X.2 e.0 e.1 e.2 x0 x1)) ]

def totalActual (s : LocalSpec) : Total (Actual s) ≔ totalActualOver s (Actual s) (idEqv (Actual s))

{` The family-level form, over genuinely nondegenerate specification bridges. `}
def totalActualBridge (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1) (v0 : Actual s0) (v1 : Actual s1)
  : Total (Br Actual s2 v0 v1)
  ≔ totalActualOver (bridgeSpec s0 s1 s2 v0 v1) (Br Actual s2 v0 v1) (actualBridgeEqv s0 s1 s2 v0 v1)

def totalActualBridgeByRel (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1) (v0 : Actual s0) (v1 : Actual s1)
  : Total (Br Actual s2 v0 v1) ≔ (rel totalActual s2) .id v0 v1

{` An arbitrary nondegenerate square: the four edge observations are
   independent inputs, with only their prescribed corners shared. `}
def squareActual
  (s00 s01 s10 s11 : LocalSpec)
  (s02 : Br LocalSpec s00 s01) (s12 : Br LocalSpec s10 s11)
  (s20 : Br LocalSpec s00 s10) (s21 : Br LocalSpec s01 s11)
  (s22 : Br (Br LocalSpec) s02 s12 s20 s21)
  (v00 : Actual s00) (v01 : Actual s01) (v10 : Actual s10) (v11 : Actual s11)
  (v02 : Br Actual s02 v00 v01) (v12 : Br Actual s12 v10 v11)
  (v20 : Br Actual s20 v00 v10) (v21 : Br Actual s21 v01 v11)
  : Total (Actual⁽ᵖᵖ⁾ s22 v02 v12 v20 v21)
  ≔ (rel totalActualBridgeByRel s02 s12 s22 v02 v12) .id v20 v21
