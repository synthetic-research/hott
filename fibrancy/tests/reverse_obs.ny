import "outer_fragment"
import "local"
import "contraction"
import "bridge_iso"
import "transfer"
import "back_transfer"
import "generic_local"

{` A relative equivalence restricts to an equivalence at image endpoints,
   with exactly the original forward map. `}
def pointEqv (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (a0 : A0) (a1 : A1) : Eqv (A2 a0 a1) (B2 (e0 .to a0) (e1 .to a1))
  ≔ let b0 ≔ e0 .to a0 in let b1 ≔ e1 .to a1 in
    let X ≔ A2 a0 a1 in let Y ≔ B2 b0 b1 in
    let f : X → Y ≔ u ↦ e2 .to u in
    fromFibre X Y f (v ↦
      let P : X → Type ≔ u ↦ Br eq B2 (f u) v rfl. rfl. in
      let Q : X → Type ≔ u ↦ eq Y (f u) v in
      let D ≔ Pair X P in let E ≔ Fibre X Y f v in
      let F : (u : X) → P u → Q u ≔ u ↦ graphBridge B0 B1 B2 b0 b0 b1 b1 rfl. rfl. (f u) v in
      let G : (u : X) → Q u → P u ≔ u ↦ graphUnbridge B0 B1 B2 b0 b0 b1 b1 rfl. rfl. (f u) v in
      let H : (u : X) (q : Q u) → eq (Q u) (F u (G u q)) q ≔ u ↦ graphRound B0 B1 B2 b0 b0 b1 b1 rfl. rfl. (f u) v in
      retractContr D E (z ↦ (z .fst,F (z .fst) (z .snd))) (z ↦ (z .fst,G (z .fst) (z .snd)))
        (z ↦ pair_graph_round X P Q F G H (z .fst) (F (z .fst) (G (z .fst) (z .snd))) (z .snd) (H (z .fst) (z .snd)))
        (contrPairBridge A0 A1 A2 (a ↦ eq B0 (e0 .to a) b0) (a ↦ eq B1 (e1 .to a) b1)
          (a ⤇ Br eq B2 (e2 .to a.2) v) (eqvFibre A0 B0 e0 b0) (eqvFibre A1 B1 e1 b1)
          (rel eqvFibre A2 B2 e2 v) a0 a1 rfl. rfl.))

def sigmaPath (X : Type) (P : X → Type) (x y : X) (p : eq X x y) (u : P x) (v : P y)
  (q : eq (P y) (outer.tr X P x y p u) v) : eq (Pair X P) (x,u) (y,v)
  ≔ match p,q [ rfl.,rfl. ↦ rfl. ]

def sigmaContr (X : Type) (P : X → Type) (c : Contr X) (d : (x : X) → Contr (P x))
  : Contr (Pair X P) ≔ (
  centre ≔ (c .centre,d (c .centre) .centre),
  contract ≔ z ↦ sigmaPath X P (z .fst) (c .centre) (c .contract (z .fst)) (z .snd) (d (c .centre) .centre)
    (d (c .centre) .contract (outer.tr X P (z .fst) (c .centre) (c .contract (z .fst)) (z .snd))))

def overFibre (X Y : Type) (P : X → Type) (Q : Y → Type) (e : Eqv X Y)
  (F : (x : X) → Eqv (P x) (Q (e .to x))) (x : X) (y : Y) (p : eq Y (e .to x) y) (v : Q y)
  : Contr (Pair (P x) (u ↦ eqd Y Q (e .to x) y p (F x .to u) v))
  ≔ match p [ rfl. ↦ eqvFibre (P x) (Q (e .to x)) (F x) v ]

def ReverseFibre (X Y : Type) (P : X → Type) (Q : Y → Type) (e : Eqv X Y)
  (F : (x : X) → Eqv (P x) (Q (e .to x))) (y : Y) (v : Q y) : Type ≔
  Pair (Pair X P) (z ↦ Pair (eq Y (e .to (z .fst)) y)
     (p ↦ eqd Y Q (e .to (z .fst)) y p (F (z .fst) .to (z .snd)) v))

def reverseFibreContr (X Y : Type) (P : X → Type) (Q : Y → Type) (e : Eqv X Y)
  (F : (x : X) → Eqv (P x) (Q (e .to x))) (y : Y) (v : Q y)
  : Contr (ReverseFibre X Y P Q e F y v)
  ≔ let D ≔ Fibre X Y (e .to) y in
    let H : D → Type ≔ z ↦ Pair (P (z .fst)) (u ↦ eqd Y Q (e .to (z .fst)) y (z .snd) (F (z .fst) .to u) v) in
    let E ≔ Pair D H in let R ≔ ReverseFibre X Y P Q e F y v in
    retractContr E R (z ↦ ((z .fst .fst,z .snd .fst),(z .fst .snd,z .snd .snd)))
      (z ↦ ((z .fst .fst,z .snd .fst),(z .fst .snd,z .snd .snd))) (z ↦ rfl.)
      (sigmaContr D H (eqvFibre X Y e y) (z ↦ overFibre X Y P Q e F (z .fst) y (z .snd) v))

def idEqv (A : Type) : Eqv A A ≔ (to ≔ a ↦ a, fro ≔ a ↦ a, fro_to ≔ a ↦ rfl., to_fro ≔ a ↦ rfl., to_fro_to ≔ a ↦ rfl.)

{` For the reverse local problem we index both observations and comparison
   codes by the original source input. No choice of inverse input is required. `}
def reverseRightSpec (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1) (Bf2 : Br isFibrant B2 Bf0 Bf1)
  : LocalSpec ≔ (
  A ≔ A0, B ≔ A0, e ≔ idEqv A0,
  O ≔ a ↦ Pair A1 (y ↦ A2 a y),
  Code ≔ a z ↦ Pair (eq B1 (e1 .to (z .fst)) (Bf2 .trr (e0 .to a)))
     (p ↦ eqd B1 (y ↦ B2 (e0 .to a) y) (e1 .to (z .fst)) (Bf2 .trr (e0 .to a)) p (e2 .to (z .snd)) (Bf2 .liftr (e0 .to a))),
  c ≔ a ↦ reverseFibreContr A1 B1 (y ↦ A2 a y) (y ↦ B2 (e0 .to a) y) e1
      (y ↦ pointEqv A0 A1 B0 B1 A2 B2 e0 e1 e2 a y) (Bf2 .trr (e0 .to a)) (Bf2 .liftr (e0 .to a)),
  selected ≔ a ↦ ((rel backTransfer A2 B2 e2 Bf2) .trr a,(rel backTransfer A2 B2 e2 Bf2) .liftr a),
  witness ≔ a ↦ ((rel backCompare A2 B2 e2 Bf2) .trr a,(rel backCompare A2 B2 e2 Bf2) .liftr a))

def reverseRightActual (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1) (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (w2 : Br FibIso A2 B2 e2 Af2 Bf2 w0 w1)
  : Actual (reverseRightSpec A0 A1 B0 B1 A2 B2 e0 e1 e2 Bf0 Bf1 Bf2) ≔ (
  obs ≔ a ↦ (Af2 .trr a,Af2 .liftr a), wit ≔ a ↦ (w2 .trr a,w2 .liftr a))

def reverseLeftSpec (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1) (Bf2 : Br isFibrant B2 Bf0 Bf1)
  : LocalSpec ≔ (
  A ≔ A1, B ≔ A1, e ≔ idEqv A1,
  O ≔ a ↦ Pair A0 (y ↦ A2 y a),
  Code ≔ a z ↦ Pair (eq B0 (e0 .to (z .fst)) (Bf2 .trl (e1 .to a)))
     (p ↦ eqd B0 (y ↦ B2 y (e1 .to a)) (e0 .to (z .fst)) (Bf2 .trl (e1 .to a)) p (e2 .to (z .snd)) (Bf2 .liftl (e1 .to a))),
  c ≔ a ↦ reverseFibreContr A0 B0 (y ↦ A2 y a) (y ↦ B2 y (e1 .to a)) e0
      (y ↦ pointEqv A0 A1 B0 B1 A2 B2 e0 e1 e2 y a) (Bf2 .trl (e1 .to a)) (Bf2 .liftl (e1 .to a)),
  selected ≔ a ↦ ((rel backTransfer A2 B2 e2 Bf2) .trl a,(rel backTransfer A2 B2 e2 Bf2) .liftl a),
  witness ≔ a ↦ ((rel backCompare A2 B2 e2 Bf2) .trl a,(rel backCompare A2 B2 e2 Bf2) .liftl a))

def reverseLeftActual (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1) (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (w2 : Br FibIso A2 B2 e2 Af2 Bf2 w0 w1)
  : Actual (reverseLeftSpec A0 A1 B0 B1 A2 B2 e0 e1 e2 Bf0 Bf1 Bf2) ≔ (
  obs ≔ a ↦ (Af2 .trl a,Af2 .liftl a), wit ≔ a ↦ (w2 .trl a,w2 .liftl a))

def idCompareAt (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1) (Af2 : Br isFibrant A2 Af0 Af1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1) (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibIso A0 B0 e0 Af0 Bf0) (w1 : FibIso A1 B1 e1 Af1 Bf1)
  (w2 : Br FibIso A2 B2 e2 Af2 Bf2 w0 w1)
  (a0 : A0) (a1 : A1) (b0 : B0) (b1 : B1)
  (p0 : eq A0 (e0 .fro b0) a0) (p1 : eq A1 (e1 .fro b1) a1)
  : FibIso (A2 a0 a1) (B2 b0 b1) (nextAt A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 b0 b1 p0 p1)
    (Af2 .id a0 a1) (Bf2 .id b0 b1)
  ≔ match p0,p1 [ rfl.,rfl. ↦ w2 .id b0 b1 ]
