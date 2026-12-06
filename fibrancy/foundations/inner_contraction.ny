import "outer_fragment"
import "dependent_equality"
import "contraction"
import "fibrancy_transfer"
import "../boundary/hereditary_inhabitance"

{` An inner contraction, independent of the chosen fibrancy witness. `}
def InnerContr (A : Type) : Type ≔ sig (
  centre : A,
  contract : (a : A) → Br A a centre )

def inner_contr_from_hereditary (A : Type) (t : Hereditary A)
  : InnerContr A
  ≔ (centre ≔ t .centre, contract ≔ a ↦ (rel t .id a (t .centre)) .centre)

def fibrant_from_hereditary (A : Type) (t : Hereditary A) : isFibrant A ≔ [
| .trr.p ↦ a ↦ t.1 .centre
| .trl.p ↦ a ↦ t.0 .centre
| .liftr.p ↦ a ↦ (t.2 .id a (t.1 .centre)) .centre
| .liftl.p ↦ a ↦ (t.2 .id (t.0 .centre) a) .centre
| .id.p ↦ a b ↦ fibrant_from_hereditary (A.2 a b) (t.2 .id a b)]

{` A supplied lift and the chosen backward lift have inner-identified sources. `}
def lift_source (A0 A1 : Type) (A2 : Br Type A0 A1) (f0 : isFibrant A0)
  (f1 : isFibrant A1) (f2 : Br isFibrant A2 f0 f1) (a0 : A0) (a1 : A1)
  (p : A2 a0 a1)
  : Br A0 a0 (f2 .trl a1)
  ≔ rel f2 .id.2 p (f2 .liftl a1) .trl (rel a1)

def inner_contr_bridge (A0 A1 : Type) (A2 : Br Type A0 A1)
  (f0 : isFibrant A0) (f1 : isFibrant A1) (f2 : Br isFibrant A2 f0 f1)
  (c0 : InnerContr A0) (c1 : InnerContr A1) (c2 : Br InnerContr A2 c0 c1)
  (a0 : A0) (a1 : A1)
  : InnerContr (A2 a0 a1)
  ≔
  let P : A0 → A1 → Type ≔ a b ↦ A2 a b in
  let F : (a : A0) (b : A1) → isFibrant (P a b) ≔ a b ↦ f2 .id a b in
  let p0 ≔ c0 .contract a0 in
  let p1 ≔ c1 .contract a1 in
  let D ≔ rel P p0 p1 in
  let Df ≔ rel F p0 p1 in
  (centre ≔ Df .trl (c2 .centre),
   contract ≔ u ↦
     lift_source (A2 a0 a1) (A2 (c0 .centre) (c1 .centre)) D (f2 .id a0 a1)
       (f2 .id (c0 .centre) (c1 .centre)) Df u (c2 .centre)
       (sym (c2 .contract u)))

def hereditary_from_inner_contr (A : Type) (f : isFibrant A)
  (c : InnerContr A)
  : Hereditary A
  ≔ [
| .centre ↦ c .centre
| .id.p ↦ a b ↦
    hereditary_from_inner_contr (A.2 a b) (f.2 .id a b)
      (inner_contr_bridge A.0 A.1 A.2 f.0 f.1 f.2 c.0 c.1 c.2 a b)]

{` Groupoid operations of the fibrant inner layer, written using the
transport methods of a parametrically varying identity family. `}
def inner_concat (A : Type) (f : isFibrant A) (x y z : A) (p : Br A x y)
  (q : Br A y z)
  : Br A x z
  ≔
  let F : (v : A) → isFibrant (Br A x v) ≔ v ↦ (rel f) .id x v in
  rel F q .trr p

def inner_inverse (A : Type) (f : isFibrant A) (x y : A) (p : Br A x y)
  : Br A y x
  ≔
  let F : (v : A) → isFibrant (Br A v x) ≔ v ↦ (rel f) .id v x in
  rel F p .trr (rel x)

{` Observational retractions preserve Hereditary if the target is fibrant.
There is no outer inverse law on the underlying representations. `}
def hereditary_inner_retract (A B : Type) (f : A → B) (g : B → A)
  (h : (b : B) → Br B (f (g b)) b) (t : Hereditary A) (Bf : isFibrant B)
  : Hereditary B
  ≔
  let c ≔ inner_contr_from_hereditary A t in
  hereditary_from_inner_contr B Bf
    (centre ≔ f (c .centre),
     contract ≔ b ↦
       inner_concat B Bf b (f (g b)) (f (c .centre))
         (inner_inverse B Bf (f (g b)) b (h b)) (rel f (c .contract (g b))))
