import "../foundations/bridge_equivalence"
import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "backward_transfer"

def isBisim (A B : Type) (R : A → B → Type) : Type ≔ codata [
| x .trr : A → B
| x .liftr : (a : A) → R a (x .trr a)
| x .trl : B → A
| x .liftl : (b : B) → R (x .trl b) b
| x .id.p
  : (a0 : A.0) (b0 : B.0) (r0 : R.0 a0 b0) (a1 : A.1) (b1 : B.1)
    (r1 : R.1 a1 b1)
    → isBisim (A.2 a0 a1) (B.2 b0 b1) (a2 b2 ↦ R.2 a2 b2 r0 r1) ]

def Outer11 (A B : Type) (R : A → B → Type) : Type ≔ sig (
  cr : (a : A) → Contr (Pair B (b ↦ R a b)),
  cl : (b : B) → Contr (Pair A (a ↦ R a b)) )

def outer11_bridge (A0 A1 : Type) (A2 : Br Type A0 A1) (B0 B1 : Type)
  (B2 : Br Type B0 B1) (R0 : A0 → B0 → Type) (R1 : A1 → B1 → Type)
  (R2 : Br ((X Y ↦ X → Y → Type) : (X Y : Type) → Type) A2 B2 R0 R1)
  (e0 : Outer11 A0 B0 R0) (e1 : Outer11 A1 B1 R1)
  (e2 : Br Outer11 A2 B2 R2 e0 e1) (a0 : A0) (b0 : B0) (r0 : R0 a0 b0)
  (a1 : A1) (b1 : B1) (r1 : R1 a1 b1)
  : Outer11 (A2 a0 a1) (B2 b0 b1) (a2 b2 ↦ R2 a2 b2 r0 r1)
  ≔ (
  cr ≔ a2 ↦
    contr_pair_bridge B0 B1 B2 (R0 a0) (R1 a1) (R2 a2) (e0 .cr a0)
      (e1 .cr a1) (e2 .cr a2) b0 b1 r0 r1,
  cl ≔ b2 ↦
    contr_pair_bridge A0 A1 A2 (a ↦ R0 a b0) (a ↦ R1 a b1) (a2 ⤇ R2 a2 b2)
      (e0 .cl b0) (e1 .cl b1) (e2 .cl b2) a0 a1 r0 r1)

def bisim_outer11 (A B : Type) (R : A → B → Type) (e : Outer11 A B R)
  : isBisim A B R
  ≔ [
| .trr ↦ a ↦ e .cr a .centre .fst
| .liftr ↦ a ↦ e .cr a .centre .snd
| .trl ↦ b ↦ e .cl b .centre .fst
| .liftl ↦ b ↦ e .cl b .centre .snd
| .id.p ↦ a0 b0 r0 a1 b1 r1 ↦
    bisim_outer11 (A.2 a0 a1) (B.2 b0 b1) (a2 b2 ↦ R.2 a2 b2 r0 r1)
      (outer11_bridge A.0 A.1 A.2 B.0 B.1 B.2 R.0 R.1 R.2 e.0 e.1 e.2 a0 b0
         r0 a1 b1 r1)]

{` Sufficient condition for the exact higher field, not a proof of the condition. `}
def ComparisonOuter11 (A B : Type) (e : Eqv A B) : Type
  ≔ Outer11 (isFibrant A) (isFibrant B) (FibrancyComparison A B e)

def comparison_bisim_from_outer11 (A B : Type) (e : Eqv A B)
  (c : ComparisonOuter11 A B e)
  : isBisim (isFibrant A) (isFibrant B) (FibrancyComparison A B e)
  ≔ bisim_outer11 (isFibrant A) (isFibrant B) (FibrancyComparison A B e) c

{` Keep the checked ordinary fields; use only the higher field of the auxiliary construction. `}
def comparison_bisim_from_outer11_lifts (A B : Type) (e : Eqv A B)
  (c : ComparisonOuter11 A B e)
  : isBisim (isFibrant A) (isFibrant B) (FibrancyComparison A B e)
  ≔ [
| .trr ↦ forward_transfer A B e
| .liftr ↦ forward_comparison A B e
| .trl ↦ backward_transfer A B e
| .liftl ↦ backward_comparison A B e
| .id.p ↦ a0 b0 w0 a1 b1 w1 ↦
    (rel comparison_bisim_from_outer11 A.2 B.2 e.2 c.2) .id a0 b0 w0 a1 b1
      w1]
