import "backward_specs"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "outer_criterion"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"

{` Hereditary inhabitance transports along outer equivalence. `}
def total_transfer (A B : Type) (e : Eqv A B) (t : Total A) : Total B ≔ [
| .centre ↦ e .to (t .centre)
| .id.p ↦ b0 b1 ↦
    total_transfer (A.2 (e.0 .fro b0) (e.1 .fro b1)) (B.2 b0 b1)
      (next A.0 A.1 A.2 B.0 B.1 B.2 e.0 e.1 e.2 b0 b1)
      (t.2 .id (e.0 .fro b0) (e.1 .fro b1))]

def pair_bridge_eqv (A0 A1 : Type) (A2 : Br Type A0 A1) (B0 : A0 → Type)
  (B1 : A1 → Type) (B2 : Br ((X ↦ X → Type) : Type → Type) A2 B0 B1)
  (a0 : A0) (a1 : A1) (b0 : B0 a0) (b1 : B1 a1)
  : Eqv (rel Pair A2 B2 (a0, b0) (a1, b1))
      (Pair (A2 a0 a1) (a2 ↦ B2 a2 b0 b1))
  ≔ (
  to ≔ z ↦ (z .fst, z .snd),
  fro ≔ z ↦ (z .fst, z .snd),
  fro_to ≔ z ↦ rfl.,
  to_fro ≔ z ↦ rfl.,
  to_fro_to ≔ z ↦ rfl.)

def Total11 (A B : Type) (R : A → B → Type) : Type ≔ sig (
  cr : (a : A) → Total (Pair B (b ↦ R a b)),
  cl : (b : B) → Total (Pair A (a ↦ R a b)) )

def total11_bridge (A0 A1 : Type) (A2 : Br Type A0 A1) (B0 B1 : Type)
  (B2 : Br Type B0 B1) (R0 : A0 → B0 → Type) (R1 : A1 → B1 → Type)
  (R2 : Br ((X Y ↦ X → Y → Type) : (X Y : Type) → Type) A2 B2 R0 R1)
  (e0 : Total11 A0 B0 R0) (e1 : Total11 A1 B1 R1)
  (e2 : Br Total11 A2 B2 R2 e0 e1) (a0 : A0) (b0 : B0) (r0 : R0 a0 b0)
  (a1 : A1) (b1 : B1) (r1 : R1 a1 b1)
  : Total11 (A2 a0 a1) (B2 b0 b1) (a2 b2 ↦ R2 a2 b2 r0 r1)
  ≔ (
  cr ≔ a2 ↦
    total_transfer (rel Pair B2 (R2 a2) (b0, r0) (b1, r1))
      (Pair (B2 b0 b1) (b2 ↦ R2 a2 b2 r0 r1))
      (pair_bridge_eqv B0 B1 B2 (R0 a0) (R1 a1) (R2 a2) b0 b1 r0 r1)
      ((e2 .cr a2) .id (b0, r0) (b1, r1)),
  cl ≔ b2 ↦
    let P2
      : Br ((X ↦ X → Type) : Type → Type) A2 (a ↦ R0 a b0) (a ↦ R1 a b1)
      ≔ a2 ⤇ R2 a2 b2 in
    total_transfer (rel Pair A2 P2 (a0, r0) (a1, r1))
      (Pair (A2 a0 a1) (a2 ↦ R2 a2 b2 r0 r1))
      (pair_bridge_eqv A0 A1 A2 (a ↦ R0 a b0) (a ↦ R1 a b1) P2 a0 a1 r0 r1)
      ((e2 .cl b2) .id (a0, r0) (a1, r1)))

def bisim_total11 (A B : Type) (R : A → B → Type) (t : Total11 A B R)
  : isBisim A B R
  ≔ [
| .trr ↦ a ↦ t .cr a .centre .fst
| .liftr ↦ a ↦ t .cr a .centre .snd
| .trl ↦ b ↦ t .cl b .centre .fst
| .liftl ↦ b ↦ t .cl b .centre .snd
| .id.p ↦ a0 b0 r0 a1 b1 r1 ↦
    bisim_total11 (A.2 a0 a1) (B.2 b0 b1) (a2 b2 ↦ R.2 a2 b2 r0 r1)
      (total11_bridge A.0 A.1 A.2 B.0 B.1 B.2 R.0 R.1 R.2 t.0 t.1 t.2 a0 b0
         r0 a1 b1 r1)]

{` The converse, keeping the representation equivalence in the
corecursive state. This proves logical equivalence, not equality of proofs. `}
import "../foundations/inverse"

def RightFibre (A B : Type) (R : A → B → Type) (a : A) : Type
  ≔ Pair B (b ↦ R a b)

def LeftFibre (A B : Type) (R : A → B → Type) (b : B) : Type
  ≔ Pair A (a ↦ R a b)

def total_right_over (A B : Type) (R : A → B → Type) (t : isBisim A B R)
  (a : A) (X : Type) (e : Eqv (RightFibre A B R a) X)
  : Total X
  ≔ [
| .centre ↦ e .to (t .trr a, t .liftr a)
| .id.p ↦ x0 x1 ↦
    let z0 ≔ e.0 .fro x0 in
    let z1 ≔ e.1 .fro x1 in
    let a0 ≔ a.0 in
    let a1 ≔ a.1 in
    let a2 ≔ a.2 in
    let b0 ≔ z0 .fst in
    let b1 ≔ z1 .fst in
    let r0 ≔ z0 .snd in
    let r1 ≔ z1 .snd in
    let D ≔ Pair (B.2 b0 b1) (b2 ↦ R.2 a2 b2 r0 r1) in
    let E ≔ rel Pair B.2 (R.2 a2) z0 z1 in
    total_right_over (A.2 a0 a1) (B.2 b0 b1) (a2' b2 ↦ R.2 a2' b2 r0 r1)
      (t.2 .id a0 b0 r0 a1 b1 r1) a2 (X.2 x0 x1)
      (compose_eqv D E (X.2 x0 x1)
         (inverse_eqv E D
            (pair_bridge_eqv B.0 B.1 B.2 (R.0 a0) (R.1 a1) (R.2 a2) b0 b1
               r0 r1))
         (next (RightFibre A.0 B.0 R.0 a0) (RightFibre A.1 B.1 R.1 a1)
            (rel RightFibre A.2 B.2 R.2 a2) X.0 X.1 X.2 e.0 e.1 e.2 x0 x1))]

def total_left_over (A B : Type) (R : A → B → Type) (t : isBisim A B R)
  (b : B) (X : Type) (e : Eqv (LeftFibre A B R b) X)
  : Total X
  ≔ [
| .centre ↦ e .to (t .trl b, t .liftl b)
| .id.p ↦ x0 x1 ↦
    let z0 ≔ e.0 .fro x0 in
    let z1 ≔ e.1 .fro x1 in
    let b0 ≔ b.0 in
    let b1 ≔ b.1 in
    let b2 ≔ b.2 in
    let a0 ≔ z0 .fst in
    let a1 ≔ z1 .fst in
    let r0 ≔ z0 .snd in
    let r1 ≔ z1 .snd in
    let P2
      : Br ((Y ↦ Y → Type) : Type → Type) A.2 (a ↦ R.0 a b0) (a ↦ R.1 a b1)
      ≔ a2 ⤇ R.2 a2 b2 in
    let D ≔ Pair (A.2 a0 a1) (a2 ↦ R.2 a2 b2 r0 r1) in
    let E ≔ rel Pair A.2 P2 z0 z1 in
    total_left_over (A.2 a0 a1) (B.2 b0 b1) (a2 b2' ↦ R.2 a2 b2' r0 r1)
      (t.2 .id a0 b0 r0 a1 b1 r1) b2 (X.2 x0 x1)
      (compose_eqv D E (X.2 x0 x1)
         (inverse_eqv E D
            (pair_bridge_eqv A.0 A.1 A.2 (a ↦ R.0 a b0) (a ↦ R.1 a b1) P2
               a0 a1 r0 r1))
         (next (LeftFibre A.0 B.0 R.0 b0) (LeftFibre A.1 B.1 R.1 b1)
            (rel LeftFibre A.2 B.2 R.2 b2) X.0 X.1 X.2 e.0 e.1 e.2 x0 x1))]

def total11_from_bisim (A B : Type) (R : A → B → Type) (t : isBisim A B R)
  : Total11 A B R
  ≔ (
  cr ≔ a ↦
    total_right_over A B R t a (RightFibre A B R a)
      (id_eqv (RightFibre A B R a)),
  cl ≔ b ↦
    total_left_over A B R t b (LeftFibre A B R b)
      (id_eqv (LeftFibre A B R b)))

{` The remaining full fibrancy comparison is equivalent to this family
of hereditary inhabitance witnesses, not outer equality contractions. `}
def FibTotal11 (A B : Type) (e : Eqv A B) : Type
  ≔ Total11 (isFibrant A) (isFibrant B) (FibIso A B e)

def fib_bisim_from_total (A B : Type) (e : Eqv A B) (t : FibTotal11 A B e)
  : isBisim (isFibrant A) (isFibrant B) (FibIso A B e)
  ≔ bisim_total11 (isFibrant A) (isFibrant B) (FibIso A B e) t

def fib_total_from_bisim (A B : Type) (e : Eqv A B)
  (t : isBisim (isFibrant A) (isFibrant B) (FibIso A B e))
  : FibTotal11 A B e
  ≔ total11_from_bisim (isFibrant A) (isFibrant B) (FibIso A B e) t
