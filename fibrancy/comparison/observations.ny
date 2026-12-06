import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"

{` A local transport-and-lift observation is a dependent pair. The comparison
records an outer path of its first component and a dependent outer path
of its second component. No UIP is used. `}
def ObsFibre (X : Type) (P : X → Type) (x : X) (u : P x) : Type
  ≔ Pair (Pair X P)
      (z ↦ Pair (eq X x (z .fst)) (p ↦ eqd X P x (z .fst) p u (z .snd)))

def obs_contract_path (X : Type) (P : X → Type) (x y : X) (u : P x)
  (v : P y) (p : eq X x y) (q : eqd X P x y p u v)
  : eq (ObsFibre X P x u) ((y, v), (p, q)) ((x, u), (rfl., rfl.))
  ≔ match p, q [ rfl., rfl. ↦ rfl. ]

def obs_contract (X : Type) (P : X → Type) (x : X) (u : P x)
  : Contr (ObsFibre X P x u)
  ≔ (
  centre ≔ ((x, u), (rfl., rfl.)),
  contract ≔ z ↦
    obs_contract_path X P x (z .fst .fst) u (z .fst .snd) (z .snd .fst)
      (z .snd .snd))

{` The exact forward local observation of FibrancyComparison, in its bridge dimension. `}
def local_right (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (a : A0)
  : Contr
      (ObsFibre B1 (b ↦ B2 (e0 .to a) b) (e1 .to (Af2 .trr a))
         (e2 .to (Af2 .liftr a)))
  ≔ obs_contract B1 (b ↦ B2 (e0 .to a) b) (e1 .to (Af2 .trr a))
      (e2 .to (Af2 .liftr a))

def local_left (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (a : A1)
  : Contr
      (ObsFibre B0 (b ↦ B2 b (e1 .to a)) (e0 .to (Af2 .trl a))
         (e2 .to (Af2 .liftl a)))
  ≔ obs_contract B0 (b ↦ B2 b (e1 .to a)) (e0 .to (Af2 .trl a))
      (e2 .to (Af2 .liftl a))

{` Pointwise contraction assembles into outer contraction of a function space
with an explicit dependent function extensionality parameter. `}
def DepFunext : Type
  ≔ (I : Type) (P : I → Type) (f g : (i : I) → P i) →
    ((i : I) → eq (P i) (f i) (g i))
    → eq ((i : I) → P i) f g

def pi_contr (I : Type) (P : I → Type) (c : (i : I) → Contr (P i))
  (ext : DepFunext)
  : Contr ((i : I) → P i)
  ≔ (
  centre ≔ i ↦ c i .centre,
  contract ≔ f ↦ ext I P f (i ↦ c i .centre) (i ↦ c i .contract (f i)))

{` Specialise the contraction to the actual observation of an arbitrary bridge of FibrancyComparison. `}
def observed_right_path (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1) (a : A0)
  : eq
      (ObsFibre B1 (b ↦ B2 (e0 .to a) b) (e1 .to (Af2 .trr a))
         (e2 .to (Af2 .liftr a)))
      ((Bf2 .trr (e0 .to a), Bf2 .liftr (e0 .to a)),
       (w2 .trr a, w2 .liftr a))
      ((e1 .to (Af2 .trr a), e2 .to (Af2 .liftr a)), (rfl., rfl.))
  ≔ (local_right A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 a) .contract
      ((Bf2 .trr (e0 .to a), Bf2 .liftr (e0 .to a)),
       (w2 .trr a, w2 .liftr a))

def observed_left_path (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1) (a : A1)
  : eq
      (ObsFibre B0 (b ↦ B2 b (e1 .to a)) (e0 .to (Af2 .trl a))
         (e2 .to (Af2 .liftl a)))
      ((Bf2 .trl (e1 .to a), Bf2 .liftl (e1 .to a)),
       (w2 .trl a, w2 .liftl a))
      ((e0 .to (Af2 .trl a), e2 .to (Af2 .liftl a)), (rfl., rfl.))
  ≔ (local_left A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 a) .contract
      ((Bf2 .trl (e1 .to a), Bf2 .liftl (e1 .to a)),
       (w2 .trl a, w2 .liftl a))
