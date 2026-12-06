import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "../foundations/inverse"
import "hereditary_inhabitance"
import "../comparison/hereditary_criterion"

{` Dependent sums of hereditarily inhabited types. Carry representation
equivalence in the recursive state so that the recursive call is direct. `}
def hereditary_sigma_over (A : Type) (P : A → Type) (t : Hereditary A)
  (c : (a : A) → Hereditary (P a)) (X : Type) (e : Eqv (Pair A P) X)
  : Hereditary X
  ≔ [
| .centre ↦ e .to (t .centre, c (t .centre) .centre)
| .id.p ↦ x0 x1 ↦
    let z0 ≔ e.0 .fro x0 in
    let z1 ≔ e.1 .fro x1 in
    let a0 ≔ z0 .fst in
    let a1 ≔ z1 .fst in
    let p0 ≔ z0 .snd in
    let p1 ≔ z1 .snd in
    let D ≔ Pair (A.2 a0 a1) (a2 ↦ P.2 a2 p0 p1) in
    let E ≔ rel Pair A.2 P.2 z0 z1 in
    hereditary_sigma_over (A.2 a0 a1) (a2 ↦ P.2 a2 p0 p1) (t.2 .id a0 a1)
      (a2 ↦ (c.2 a2) .id p0 p1) (X.2 x0 x1)
      (compose_eqv D E (X.2 x0 x1)
         (inverse_eqv E D
            (pair_bridge_eqv A.0 A.1 A.2 P.0 P.1 P.2 a0 a1 p0 p1))
         (bridge_equiv (Pair A.0 P.0) (Pair A.1 P.1) (rel Pair A.2 P.2) X.0
            X.1 X.2 e.0 e.1 e.2 x0 x1))]

def hereditary_sigma (A : Type) (P : A → Type) (t : Hereditary A)
  (c : (a : A) → Hereditary (P a))
  : Hereditary (Pair A P)
  ≔ hereditary_sigma_over A P t c (Pair A P) (id_eqv (Pair A P))

def Pi (A : Type) (P : A → Type) : Type ≔ (a : A) → P a

def pi_bridge_eqv (A0 A1 : Type) (A2 : Br Type A0 A1) (P0 : A0 → Type)
  (P1 : A1 → Type) (P2 : Br ((Y ↦ Y → Type) : Type → Type) A2 P0 P1)
  (f0 : Pi A0 P0) (f1 : Pi A1 P1)
  : Eqv
      (Pi (Inputs A0 A1 A2)
         (z ↦ P2 (z .snd) (f0 (z .fst .fst)) (f1 (z .fst .snd))))
      (Br Pi A2 P2 f0 f1)
  ≔ (
  to ≔ f ↦ z ⤇ f ((z.0, z.1), z.2),
  fro ≔ g z ↦ g (z .snd),
  fro_to ≔ f ↦ rfl.,
  to_fro ≔ g ↦ rfl.,
  to_fro_to ≔ f ↦ rfl.)

{` No inhabitance of the domain is needed. `}
def hereditary_pi_over (A : Type) (P : A → Type)
  (c : (a : A) → Hereditary (P a)) (X : Type) (e : Eqv (Pi A P) X)
  : Hereditary X
  ≔ [
| .centre ↦ e .to (a ↦ c a .centre)
| .id.p ↦ x0 x1 ↦
    let f0 ≔ e.0 .fro x0 in
    let f1 ≔ e.1 .fro x1 in
    let I ≔ Inputs A.0 A.1 A.2 in
    let Q : I → Type
      ≔ z ↦ P.2 (z .snd) (f0 (z .fst .fst)) (f1 (z .fst .snd)) in
    hereditary_pi_over I Q
      (z ↦ (c.2 (z .snd)) .id (f0 (z .fst .fst)) (f1 (z .fst .snd)))
      (X.2 x0 x1)
      (compose_eqv (Pi I Q) (Br Pi A.2 P.2 f0 f1) (X.2 x0 x1)
         (pi_bridge_eqv A.0 A.1 A.2 P.0 P.1 P.2 f0 f1)
         (bridge_equiv (Pi A.0 P.0) (Pi A.1 P.1) (rel Pi A.2 P.2) X.0 X.1
            X.2 e.0 e.1 e.2 x0 x1))]

def hereditary_pi (A : Type) (P : A → Type)
  (c : (a : A) → Hereditary (P a))
  : Hereditary (Pi A P)
  ≔ hereditary_pi_over A P c (Pi A P) (id_eqv (Pi A P))
