import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "backward_transfer"

{` Canonical boundaries: no outer contraction assumption is needed. `}
def higher_forward (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1)
  : Br isFibrant B2 (forward_transfer A0 B0 e0 Af0)
      (forward_transfer A1 B1 e1 Af1)
  ≔ rel forward_transfer A2 B2 e2 Af2

def higher_forward_lift (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1)
  : Br FibrancyComparison A2 B2 e2 Af2 (rel forward_transfer A2 B2 e2 Af2)
      (forward_comparison A0 B0 e0 Af0) (forward_comparison A1 B1 e1 Af1)
  ≔ rel forward_comparison A2 B2 e2 Af2

def higher_backward (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  : Br isFibrant A2 (backward_transfer A0 B0 e0 Bf0)
      (backward_transfer A1 B1 e1 Bf1)
  ≔ rel backward_transfer A2 B2 e2 Bf2

def higher_backward_lift (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  : Br FibrancyComparison A2 B2 e2 (rel backward_transfer A2 B2 e2 Bf2) Bf2
      (backward_comparison A0 B0 e0 Bf0) (backward_comparison A1 B1 e1 Bf1)
  ≔ rel backward_comparison A2 B2 e2 Bf2

{` Arbitrary related endpoints can be aligned using paths of dependent total pairs.
Only the exact two boundary paths are needed for this one-dimensional lift. `}
def ForwardPair (A B : Type) (e : Eqv A B) (a : isFibrant A) : Type
  ≔ Pair (isFibrant B) (b ↦ FibrancyComparison A B e a b)

def forward_pair_centre (A B : Type) (e : Eqv A B) (a : isFibrant A)
  : ForwardPair A B e a
  ≔ (forward_transfer A B e a, forward_comparison A B e a)

def higher_forward_pair (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (a0 : isFibrant A0) (a1 : isFibrant A1)
  (a2 : Br isFibrant A2 a0 a1) (z0 : ForwardPair A0 B0 e0 a0)
  (z1 : ForwardPair A1 B1 e1 a1)
  (p0 : eq (ForwardPair A0 B0 e0 a0) z0 (forward_pair_centre A0 B0 e0 a0))
  (p1 : eq (ForwardPair A1 B1 e1 a1) z1 (forward_pair_centre A1 B1 e1 a1))
  : Pair (Br isFibrant B2 (z0 .fst) (z1 .fst))
      (b2 ↦ Br FibrancyComparison A2 B2 e2 a2 b2 (z0 .snd) (z1 .snd))
  ≔
  let w
    ≔ bridge_back (ForwardPair A0 B0 e0 a0) (ForwardPair A1 B1 e1 a1)
        (rel ForwardPair A2 B2 e2 a2) z0 (forward_pair_centre A0 B0 e0 a0)
        z1 (forward_pair_centre A1 B1 e1 a1) p0 p1
        (rel forward_pair_centre A2 B2 e2 a2) in
  (w .fst, w .snd)

def BackwardPair (A B : Type) (e : Eqv A B) (b : isFibrant B) : Type
  ≔ Pair (isFibrant A) (a ↦ FibrancyComparison A B e a b)

def backward_pair_centre (A B : Type) (e : Eqv A B) (b : isFibrant B)
  : BackwardPair A B e b
  ≔ (backward_transfer A B e b, backward_comparison A B e b)

def higher_backward_pair (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (b0 : isFibrant B0) (b1 : isFibrant B1)
  (b2 : Br isFibrant B2 b0 b1) (z0 : BackwardPair A0 B0 e0 b0)
  (z1 : BackwardPair A1 B1 e1 b1)
  (p0 : eq (BackwardPair A0 B0 e0 b0) z0 (backward_pair_centre A0 B0 e0 b0))
  (p1 : eq (BackwardPair A1 B1 e1 b1) z1 (backward_pair_centre A1 B1 e1 b1))
  : Pair (Br isFibrant A2 (z0 .fst) (z1 .fst))
      (a2 ↦ Br FibrancyComparison A2 B2 e2 a2 b2 (z0 .snd) (z1 .snd))
  ≔
  let w
    ≔ bridge_back (BackwardPair A0 B0 e0 b0) (BackwardPair A1 B1 e1 b1)
        (rel BackwardPair A2 B2 e2 b2) z0
        (backward_pair_centre A0 B0 e0 b0) z1
        (backward_pair_centre A1 B1 e1 b1) p0 p1
        (rel backward_pair_centre A2 B2 e2 b2) in
  (w .fst, w .snd)
