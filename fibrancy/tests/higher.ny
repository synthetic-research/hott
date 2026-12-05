import "outer_fragment"
import "contraction"
import "bridge_iso"
import "transfer"
import "back_transfer"

{` Canonical boundaries: no outer contraction assumption is needed. `}
def higherForward (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1)
  : Br isFibrant B2 (transfer A0 B0 e0 Af0) (transfer A1 B1 e1 Af1)
  ≔ rel transfer A2 B2 e2 Af2

def higherForwardLift (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1)
  : Br FibIso A2 B2 e2 Af2 (rel transfer A2 B2 e2 Af2)
      (transferCompare A0 B0 e0 Af0) (transferCompare A1 B1 e1 Af1)
  ≔ rel transferCompare A2 B2 e2 Af2

def higherBackward (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  : Br isFibrant A2 (backTransfer A0 B0 e0 Bf0) (backTransfer A1 B1 e1 Bf1)
  ≔ rel backTransfer A2 B2 e2 Bf2

def higherBackwardLift (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  : Br FibIso A2 B2 e2 (rel backTransfer A2 B2 e2 Bf2) Bf2
      (backCompare A0 B0 e0 Bf0) (backCompare A1 B1 e1 Bf1)
  ≔ rel backCompare A2 B2 e2 Bf2

{` Arbitrary related endpoints can be aligned using paths of dependent total pairs.
   Only the exact two boundary paths are needed for this one-dimensional lift. `}
def ForwardPair (A B : Type) (e : Eqv A B) (a : isFibrant A) : Type ≔
  Pair (isFibrant B) (b ↦ FibIso A B e a b)
def forwardCentre (A B : Type) (e : Eqv A B) (a : isFibrant A) : ForwardPair A B e a ≔
  (transfer A B e a,transferCompare A B e a)

def higherForwardPair (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (a0 : isFibrant A0) (a1 : isFibrant A1) (a2 : Br isFibrant A2 a0 a1)
  (z0 : ForwardPair A0 B0 e0 a0) (z1 : ForwardPair A1 B1 e1 a1)
  (p0 : eq (ForwardPair A0 B0 e0 a0) z0 (forwardCentre A0 B0 e0 a0))
  (p1 : eq (ForwardPair A1 B1 e1 a1) z1 (forwardCentre A1 B1 e1 a1))
  : Pair (Br isFibrant B2 (z0 .fst) (z1 .fst))
      (b2 ↦ Br FibIso A2 B2 e2 a2 b2 (z0 .snd) (z1 .snd))
  ≔ let w ≔ bridge_back (ForwardPair A0 B0 e0 a0) (ForwardPair A1 B1 e1 a1)
      (rel ForwardPair A2 B2 e2 a2) z0 (forwardCentre A0 B0 e0 a0) z1 (forwardCentre A1 B1 e1 a1)
      p0 p1 (rel forwardCentre A2 B2 e2 a2) in
    (w .fst,w .snd)

def BackwardPair (A B : Type) (e : Eqv A B) (b : isFibrant B) : Type ≔
  Pair (isFibrant A) (a ↦ FibIso A B e a b)
def backwardCentre (A B : Type) (e : Eqv A B) (b : isFibrant B) : BackwardPair A B e b ≔
  (backTransfer A B e b,backCompare A B e b)

def higherBackwardPair (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (b0 : isFibrant B0) (b1 : isFibrant B1) (b2 : Br isFibrant B2 b0 b1)
  (z0 : BackwardPair A0 B0 e0 b0) (z1 : BackwardPair A1 B1 e1 b1)
  (p0 : eq (BackwardPair A0 B0 e0 b0) z0 (backwardCentre A0 B0 e0 b0))
  (p1 : eq (BackwardPair A1 B1 e1 b1) z1 (backwardCentre A1 B1 e1 b1))
  : Pair (Br isFibrant A2 (z0 .fst) (z1 .fst))
      (a2 ↦ Br FibIso A2 B2 e2 a2 b2 (z0 .snd) (z1 .snd))
  ≔ let w ≔ bridge_back (BackwardPair A0 B0 e0 b0) (BackwardPair A1 B1 e1 b1)
      (rel BackwardPair A2 B2 e2 b2) z0 (backwardCentre A0 B0 e0 b0) z1 (backwardCentre A1 B1 e1 b1)
      p0 p1 (rel backwardCentre A2 B2 e2 b2) in
    (w .fst,w .snd)
