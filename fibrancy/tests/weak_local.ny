import "outer_fragment"
import "local"
import "contraction"
import "bridge_iso"
import "local_boundary"
import "uniform_local"
import "total_criterion"
import "reverse_obs"

{` Local total fibres need not be outer-contractible. `}
def WeakSpec : Type ≔ sig (
  A : Type, B : Type, e : Eqv A B,
  O : B → Type,
  Code : (a : A) → O (e .to a) → Type,
  c : (a : A) → Total (Pair (O (e .to a)) (Code a)))

def WeakActual (s : WeakSpec) : Type ≔ sig (
  obs : (b : s .B) → s .O b,
  wit : (a : s .A) → s .Code a (obs (s .e .to a)))

def obsAtImage (s : WeakSpec) (a : s .A) : s .O (s .e .to a) ≔ s .c a .centre .fst

def chooseObs (s : WeakSpec) (b : s .B) : s .O b ≔
  outer.tr (s .B) (s .O) (s .e .to (s .e .fro b)) b (s .e .to_fro b) (obsAtImage s (s .e .fro b))

def chooseCoherence (s : WeakSpec) (a : s .A) : eq (s .O (s .e .to a)) (chooseObs s (s .e .to a)) (obsAtImage s a) ≔
  imageCoherence (s .A) (s .B) (s .e .to) (s .O) (obsAtImage s)
    (s .e .fro (s .e .to a)) a (s .e .fro_to a) (s .e .to_fro (s .e .to a)) (s .e .to_fro_to a)

def chooseWit (s : WeakSpec) (a : s .A) : s .Code a (chooseObs s (s .e .to a)) ≔
  outer.tr (s .O (s .e .to a)) (s .Code a) (obsAtImage s a) (chooseObs s (s .e .to a))
    (eq.inv (s .O (s .e .to a)) (chooseObs s (s .e .to a)) (obsAtImage s a) (chooseCoherence s a)) (s .c a .centre .snd)

def chooseActual (s : WeakSpec) : WeakActual s ≔ (obs ≔ chooseObs s, wit ≔ chooseWit s)

def weakBridgeSpec (s0 s1 : WeakSpec) (s2 : Br WeakSpec s0 s1) (v0 : WeakActual s0) (v1 : WeakActual s1) : WeakSpec ≔ (
  A ≔ Inputs (s0 .A) (s1 .A) (s2 .A),
  B ≔ Inputs (s0 .B) (s1 .B) (s2 .B),
  e ≔ inputEqv (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e) (s1 .e) (s2 .e),
  O ≔ b ↦ s2 .O (b .snd) (v0 .obs (b .fst .fst)) (v1 .obs (b .fst .snd)),
  Code ≔ a z ↦ s2 .Code (a .snd) z (v0 .wit (a .fst .fst)) (v1 .wit (a .fst .snd)),
  c ≔ a ↦
    let X0 ≔ s0 .O (s0 .e .to (a .fst .fst)) in let X1 ≔ s1 .O (s1 .e .to (a .fst .snd)) in
    let X2 ≔ s2 .O (s2 .e .to (a .snd)) in
    let P0 ≔ s0 .Code (a .fst .fst) in let P1 ≔ s1 .Code (a .fst .snd) in let P2 ≔ s2 .Code (a .snd) in
    let x0 ≔ v0 .obs (s0 .e .to (a .fst .fst)) in let x1 ≔ v1 .obs (s1 .e .to (a .fst .snd)) in
    let p0 ≔ v0 .wit (a .fst .fst) in let p1 ≔ v1 .wit (a .fst .snd) in
    totalTransfer (rel Pair X2 P2 (x0,p0) (x1,p1)) (Pair (X2 x0 x1) (x2 ↦ P2 x2 p0 p1))
      (pairBridgeEqv X0 X1 X2 P0 P1 P2 x0 x1 p0 p1) ((s2 .c (a .snd)) .id (x0,p0) (x1,p1)))

def packWeak (s0 s1 : WeakSpec) (s2 : Br WeakSpec s0 s1) (v0 : WeakActual s0) (v1 : WeakActual s1)
  (v2 : Br WeakActual s2 v0 v1) : WeakActual (weakBridgeSpec s0 s1 s2 v0 v1) ≔ (
    obs ≔ b ↦ v2 .obs (b .snd), wit ≔ a ↦ v2 .wit (a .snd))

def unpackWeak (s0 s1 : WeakSpec) (s2 : Br WeakSpec s0 s1) (v0 : WeakActual s0) (v1 : WeakActual s1)
  (u : WeakActual (weakBridgeSpec s0 s1 s2 v0 v1)) : Br WeakActual s2 v0 v1 ≔ (
    obs ≔ b ⤇ u .obs ((b.0,b.1),b.2), wit ≔ a ⤇ u .wit ((a.0,a.1),a.2))

def weakBridgeEqv (s0 s1 : WeakSpec) (s2 : Br WeakSpec s0 s1) (v0 : WeakActual s0) (v1 : WeakActual s1)
  : Eqv (WeakActual (weakBridgeSpec s0 s1 s2 v0 v1)) (Br WeakActual s2 v0 v1) ≔ (
    to ≔ unpackWeak s0 s1 s2 v0 v1, fro ≔ packWeak s0 s1 s2 v0 v1,
    fro_to ≔ u ↦ rfl., to_fro ≔ v ↦ rfl., to_fro_to ≔ u ↦ rfl.)

def totalWeakOver (s : WeakSpec) (X : Type) (e : Eqv (WeakActual s) X) : Total X ≔ [
| .centre ↦ e .to (chooseActual s)
| .id.p ↦ x0 x1 ↦
    let v0 ≔ e.0 .fro x0 in let v1 ≔ e.1 .fro x1 in
    totalWeakOver (weakBridgeSpec s.0 s.1 s.2 v0 v1) (X.2 x0 x1)
      (composeEqv (WeakActual (weakBridgeSpec s.0 s.1 s.2 v0 v1)) (Br WeakActual s.2 v0 v1) (X.2 x0 x1)
        (weakBridgeEqv s.0 s.1 s.2 v0 v1)
        (next (WeakActual s.0) (WeakActual s.1) (rel WeakActual s.2) X.0 X.1 X.2 e.0 e.1 e.2 x0 x1))]

def totalWeak (s : WeakSpec) : Total (WeakActual s) ≔ totalWeakOver s (WeakActual s) (idEqv (WeakActual s))
