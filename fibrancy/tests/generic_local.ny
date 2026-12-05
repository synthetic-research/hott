import "outer_fragment"
import "local"
import "contraction"
import "bridge_iso"
import "local_boundary"

def LocalSpec : Type ≔ sig (
  A : Type, B : Type, e : Eqv A B,
  O : B → Type,
  Code : (a : A) → O (e .to a) → Type,
  c : (a : A) → Contr (Pair (O (e .to a)) (Code a)),
  selected : (b : B) → O b,
  witness : (a : A) → Code a (selected (e .to a)))

def Actual (s : LocalSpec) : Type ≔ sig (
  obs : (b : s .B) → s .O b,
  wit : (a : s .A) → s .Code a (obs (s .e .to a)))

def Tuple (s : LocalSpec) (a : s .A) : Type ≔ Pair (s .O (s .e .to a)) (s .Code a)
def actualTuple (s : LocalSpec) (v : Actual s) (a : s .A) : Tuple s a ≔ (v .obs (s .e .to a),v .wit a)
def selectedTuple (s : LocalSpec) (a : s .A) : Tuple s a ≔ (s .selected (s .e .to a),s .witness a)

def tuplePath (s : LocalSpec) (v : Actual s) (a : s .A)
  : eq (Tuple s a) (actualTuple s v a) (selectedTuple s a)
  ≔ let c ≔ s .c a in eq.cat (Tuple s a) (actualTuple s v a) (c .centre) (selectedTuple s a)
    (c .contract (actualTuple s v a)) (eq.inv (Tuple s a) (selectedTuple s a) (c .centre) (c .contract (selectedTuple s a)))

def pathAtImage (s : LocalSpec) (v : Actual s) (a : s .A)
  : eq (s .O (s .e .to a)) (v .obs (s .e .to a)) (s .selected (s .e .to a))
  ≔ outer.ap (Tuple s a) (s .O (s .e .to a)) (z ↦ z .fst) (actualTuple s v a) (selectedTuple s a) (tuplePath s v a)

def pathAt (s : LocalSpec) (v : Actual s) (b : s .B)
  : eq (s .O b) (v .obs b) (s .selected b)
  ≔ outer.tr (s .B) (b ↦ eq (s .O b) (v .obs b) (s .selected b))
      (s .e .to (s .e .fro b)) b (s .e .to_fro b) (pathAtImage s v (s .e .fro b))

def pathImageLaw (s : LocalSpec) (v : Actual s) (a : s .A)
  : eq (eq (s .O (s .e .to a)) (v .obs (s .e .to a)) (s .selected (s .e .to a)))
    (pathAt s v (s .e .to a)) (pathAtImage s v a)
  ≔ imageCoherence (s .A) (s .B) (s .e .to) (b ↦ eq (s .O b) (v .obs b) (s .selected b))
    (pathAtImage s v) (s .e .fro (s .e .to a)) a (s .e .fro_to a)
    (s .e .to_fro (s .e .to a)) (s .e .to_fro_to a)

def localCross (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1)
  (v0 : Actual s0) (v1 : Actual s1) (b0 : s0 .B) (b1 : s1 .B) (b2 : s2 .B b0 b1)
  : s2 .O b2 (v0 .obs b0) (v1 .obs b1)
  ≔ bridge_back (s0 .O b0) (s1 .O b1) (s2 .O b2) (v0 .obs b0) (s0 .selected b0)
    (v1 .obs b1) (s1 .selected b1) (pathAt s0 v0 b0) (pathAt s1 v1 b1) (s2 .selected b2)

def fullCross (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1)
  (v0 : Actual s0) (v1 : Actual s1) (a0 : s0 .A) (a1 : s1 .A) (a2 : s2 .A a0 a1)
  : (rel Tuple s2 a2) (actualTuple s0 v0 a0) (actualTuple s1 v1 a1)
  ≔ bridge_back (Tuple s0 a0) (Tuple s1 a1) (rel Tuple s2 a2)
    (actualTuple s0 v0 a0) (selectedTuple s0 a0) (actualTuple s1 v1 a1) (selectedTuple s1 a1)
    (tuplePath s0 v0 a0) (tuplePath s1 v1 a1) (rel selectedTuple s2 a2)

def localCoherence (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1)
  (v0 : Actual s0) (v1 : Actual s1) (a0 : s0 .A) (a1 : s1 .A) (a2 : s2 .A a0 a1)
  : eq (s2 .O (s2 .e .to a2) (v0 .obs (s0 .e .to a0)) (v1 .obs (s1 .e .to a1)))
    ((fullCross s0 s1 s2 v0 v1 a0 a1 a2) .fst)
    (localCross s0 s1 s2 v0 v1 (s0 .e .to a0) (s1 .e .to a1) (s2 .e .to a2))
  ≔ let F0 : Type ≔ Tuple s0 a0 in let F1 : Type ≔ Tuple s1 a1 in let F2 : Br Type F0 F1 ≔ rel Tuple s2 a2 in
    let D0 : Type ≔ s0 .O (s0 .e .to a0) in let D1 : Type ≔ s1 .O (s1 .e .to a1) in let D2 : Br Type D0 D1 ≔ s2 .O (s2 .e .to a2) in
    let u0 ≔ actualTuple s0 v0 a0 in let u1 ≔ actualTuple s1 v1 a1 in
    let v0' ≔ selectedTuple s0 a0 in let v1' ≔ selectedTuple s1 a1 in let v2 ≔ rel selectedTuple s2 a2 in
    let p0 ≔ tuplePath s0 v0 a0 in let p1 ≔ tuplePath s1 v1 a1 in
    let q0 ≔ pathAtImage s0 v0 a0 in let q1 ≔ pathAtImage s1 v1 a1 in
    let r0 ≔ pathAt s0 v0 (s0 .e .to a0) in let r1 ≔ pathAt s1 v1 (s1 .e .to a1) in
    let h0 ≔ pathImageLaw s0 v0 a0 in let h1 ≔ pathImageLaw s1 v1 a1 in
    eq.cat (D2 (u0 .fst) (u1 .fst))
      ((fullCross s0 s1 s2 v0 v1 a0 a1 a2) .fst)
      (bridge_back D0 D1 D2 (u0 .fst) (v0' .fst) (u1 .fst) (v1' .fst) q0 q1 (v2 .fst))
      (localCross s0 s1 s2 v0 v1 (s0 .e .to a0) (s1 .e .to a1) (s2 .e .to a2))
      (bridgeBackNatural F0 F1 D0 D1 F2 D2 (z ↦ z .fst) (z ↦ z .fst) (z ⤇ z .fst) u0 v0' u1 v1' p0 p1 v2)
      (bridgeBackRepath D0 D1 D2 (u0 .fst) (v0' .fst) (u1 .fst) (v1' .fst) q0 r0 q1 r1
        (eq.inv (eq D0 (u0 .fst) (v0' .fst)) r0 q0 h0)
        (eq.inv (eq D1 (u1 .fst) (v1' .fst)) r1 q1 h1) (v2 .fst))

def localCrossLift (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1)
  (v0 : Actual s0) (v1 : Actual s1) (a0 : s0 .A) (a1 : s1 .A) (a2 : s2 .A a0 a1)
  : s2 .Code a2 (localCross s0 s1 s2 v0 v1 (s0 .e .to a0) (s1 .e .to a1) (s2 .e .to a2)) (v0 .wit a0) (v1 .wit a1)
  ≔ let X ≔ s2 .O (s2 .e .to a2) (v0 .obs (s0 .e .to a0)) (v1 .obs (s1 .e .to a1)) in
    let P : X → Type ≔ z ↦ s2 .Code a2 z (v0 .wit a0) (v1 .wit a1) in
    let u ≔ fullCross s0 s1 s2 v0 v1 a0 a1 a2 in
    outer.tr X P (u .fst) (localCross s0 s1 s2 v0 v1 (s0 .e .to a0) (s1 .e .to a1) (s2 .e .to a2))
      (localCoherence s0 s1 s2 v0 v1 a0 a1 a2) (u .snd)
