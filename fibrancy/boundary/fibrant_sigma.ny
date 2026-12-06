import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../foundations/inverse"
import "../comparison/backward_specs"
import "../comparison/hereditary_criterion"
import "hereditary_inhabitance"
import "closed_lift_presentation"

{` A fixed signature for dependent sums of fibrant types. `}
def SigmaState : Type ≔ sig (
  A : Type,
  P : A → Type,
  Af : isFibrant A,
  Pf : (a : A) → isFibrant (P a) )

def SigmaType (s : SigmaState) : Type ≔ Pair (s .A) (s .P)

def sigma_right (s0 s1 : SigmaState) (s2 : Br SigmaState s0 s1)
  (u : SigmaType s0)
  : Pair (SigmaType s1) (v ↦ rel SigmaType s2 u v)
  ≔
  let a ≔ s2 .Af .trr (u .fst) in
  let p ≔ s2 .Af .liftr (u .fst) in
  let f ≔ s2 .Pf p in
  ((a, f .trr (u .snd)), (p, f .liftr (u .snd)))

def sigma_left (s0 s1 : SigmaState) (s2 : Br SigmaState s0 s1)
  (v : SigmaType s1)
  : Pair (SigmaType s0) (u ↦ rel SigmaType s2 u v)
  ≔
  let a ≔ s2 .Af .trl (v .fst) in
  let p ≔ s2 .Af .liftl (v .fst) in
  let f ≔ s2 .Pf p in
  ((a, f .trl (v .snd)), (p, f .liftl (v .snd)))

def sigma_child (s0 s1 : SigmaState) (s2 : Br SigmaState s0 s1)
  (u : SigmaType s0) (v : SigmaType s1)
  : SigmaState
  ≔ (
  A ≔ s2 .A (u .fst) (v .fst),
  P ≔ a ↦ s2 .P a (u .snd) (v .snd),
  Af ≔ s2 .Af .id (u .fst) (v .fst),
  Pf ≔ a ↦ (s2 .Pf a) .id (u .snd) (v .snd))

def sigma_child_eqv (s0 s1 : SigmaState) (s2 : Br SigmaState s0 s1)
  (u : SigmaType s0) (v : SigmaType s1)
  : Eqv (SigmaType (sigma_child s0 s1 s2 u v)) (rel SigmaType s2 u v)
  ≔ (
  to ≔ z ↦ (z .fst, z .snd),
  fro ≔ z ↦ (z .fst, z .snd),
  fro_to ≔ z ↦ rfl.,
  to_fro ≔ z ↦ rfl.,
  to_fro_to ≔ z ↦ rfl.)

def sigma_presentation : ClosedLiftPresentation SigmaState SigmaType ≔ [
| .right.p ↦ sigma_right
| .left.p ↦ sigma_left
| .next.p ↦ s0 s1 s2 u v ↦ (
    sigma_child s0 s1 s2 u v,
    sigma_child_eqv s0 s1 s2 u v)]

def fibrant_sigma (A : Type) (P : A → Type) (f : isFibrant A)
  (g : (a : A) → isFibrant (P a))
  : isFibrant (Pair A P)
  ≔ fibrant_presented SigmaState SigmaType sigma_presentation
      (A ≔ A, P ≔ P, Af ≔ f, Pf ≔ g)

def fibrant_pair (A B : Type) (f : isFibrant A) (g : isFibrant B)
  : isFibrant (Pair A (a ↦ B))
  ≔ fibrant_sigma A (a ↦ B) f (a ↦ g)

def fibrant_inputs (A B : Type) (R : Br Type A B) (f : isFibrant A)
  (g : isFibrant B) (h : Br isFibrant R f g)
  : isFibrant (Inputs A B R)
  ≔ fibrant_sigma (Pair A (a ↦ B)) (z ↦ R (z .fst) (z .snd))
      (fibrant_pair A B f g) (z ↦ h .id (z .fst) (z .snd))
