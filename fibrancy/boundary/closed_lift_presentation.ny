import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../foundations/bridge_equivalence"
import "hereditary_inhabitance"
import "../comparison/backward_specs"

{` Fixed higher signature. A representation of each relative fibre
closes the fresh recursive state; right/left only prescribe ONE
endpoint witness. The next representation must retain both. `}
def ClosedLiftPresentation (S : Type) (T : S → Type) : Type ≔ codata [
| m .right.p
  : (s0 : S.0) (s1 : S.1) (s2 : S.2 s0 s1) (a : T.0 s0)
    → Pair (T.1 s1) (b ↦ T.2 s2 a b)
| m .left.p
  : (s0 : S.0) (s1 : S.1) (s2 : S.2 s0 s1) (b : T.1 s1)
    → Pair (T.0 s0) (a ↦ T.2 s2 a b)
| m .next.p
  : (s0 : S.0) (s1 : S.1) (s2 : S.2 s0 s1) (a : T.0 s0) (b : T.1 s1)
    → Pair S.0 (s ↦ Eqv (T.0 s) (T.2 s2 a b)) ]

{` The full representation equivalence is carried as input, and the
recursive call is directly the child clause. No recursive result is
wrapped in transfer or recovered from ordinary projections. `}
def fibrant_presented_over (S : Type) (T : S → Type)
  (m : ClosedLiftPresentation S T) (s : S) (X : Type) (e : Eqv (T s) X)
  : isFibrant X
  ≔ [
| .trr.p ↦ a ↦ e.1 .to (m.2 .right s.0 s.1 s.2 (e.0 .fro a) .fst)
| .trl.p ↦ b ↦ e.0 .to (m.2 .left s.0 s.1 s.2 (e.1 .fro b) .fst)
| .liftr.p ↦ a ↦
    let w ≔ m.2 .right s.0 s.1 s.2 (e.0 .fro a) in
    outer.tr X.0 (x ↦ X.2 x (e.1 .to (w .fst))) (e.0 .to (e.0 .fro a)) a
      (e.0 .to_fro a) (e.2 .to (w .snd))
| .liftl.p ↦ b ↦
    let w ≔ m.2 .left s.0 s.1 s.2 (e.1 .fro b) in
    outer.tr X.1 (x ↦ X.2 (e.0 .to (w .fst)) x) (e.1 .to (e.1 .fro b)) b
      (e.1 .to_fro b) (e.2 .to (w .snd))
| .id.p ↦ a b ↦
    let u ≔ e.0 .fro a in
    let v ≔ e.1 .fro b in
    let k ≔ m.2 .next s.0 s.1 s.2 u v in
    fibrant_presented_over S.0 T.0 m.0 (k .fst) (X.2 a b)
      (compose_eqv (T.0 (k .fst)) (T.2 s.2 u v) (X.2 a b) (k .snd)
         (bridge_equiv (T.0 s.0) (T.1 s.1) (T.2 s.2) X.0 X.1 X.2 e.0 e.1
            e.2 a b))]

def fibrant_presented (S : Type) (T : S → Type)
  (m : ClosedLiftPresentation S T) (s : S)
  : isFibrant (T s)
  ≔ fibrant_presented_over S T m s (T s) (id_eqv (T s))

{` The interpreter actually computes the chosen one-sided lifts in
a nondegenerate higher action when the outer representation is id. `}
def presented_right_law (S0 S1 : Type) (S2 : Br Type S0 S1)
  (T0 : S0 → Type) (T1 : S1 → Type)
  (T2 : Br ((Z ↦ Z → Type) : Type → Type) S2 T0 T1)
  (m0 : ClosedLiftPresentation S0 T0) (m1 : ClosedLiftPresentation S1 T1)
  (m2 : Br ClosedLiftPresentation S2 T2 m0 m1) (s0 : S0) (s1 : S1)
  (s2 : S2 s0 s1) (a : T0 s0)
  : eq (Pair (T1 s1) (b ↦ T2 s2 a b))
      (let f ≔ rel fibrant_presented S2 T2 m2 s2 in (f .trr a, f .liftr a))
      (m2 .right s0 s1 s2 a)
  ≔ rfl.

def presented_left_law (S0 S1 : Type) (S2 : Br Type S0 S1) (T0 : S0 → Type)
  (T1 : S1 → Type) (T2 : Br ((Z ↦ Z → Type) : Type → Type) S2 T0 T1)
  (m0 : ClosedLiftPresentation S0 T0) (m1 : ClosedLiftPresentation S1 T1)
  (m2 : Br ClosedLiftPresentation S2 T2 m0 m1) (s0 : S0) (s1 : S1)
  (s2 : S2 s0 s1) (b : T1 s1)
  : eq (Pair (T0 s0) (a ↦ T2 s2 a b))
      (let f ≔ rel fibrant_presented S2 T2 m2 s2 in (f .trl b, f .liftl b))
      (m2 .left s0 s1 s2 b)
  ≔ rfl.
