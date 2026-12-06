import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../foundations/inner_contraction"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "hereditary_assembly"
import "closed_lift_presentation"
import "fibrant_sigma"
import "fibrant_slices"

{` The fibre family is fibrant, with its actual higher action;
ordinary pointwise lift operations alone would not suffice. `}
def PiState : Type ≔ sig (
  A : Type,
  P : A → Type,
  Af : isFibrant A,
  Pf : (a : A) → isFibrant (P a) )

def PiType (s : PiState) : Type ≔ Pi (s .A) (s .P)

def pi_source_state (s0 s1 : PiState) (s2 : Br PiState s0 s1) (b : s1 .A)
  : SliceState
  ≔ (
  A ≔ s0 .A,
  B ≔ s1 .A,
  R ≔ s2 .A,
  Af ≔ s0 .Af,
  Bf ≔ s1 .Af,
  Rf ≔ s2 .Af,
  b ≔ b)

def pi_target_state (s0 s1 : PiState) (s2 : Br PiState s0 s1) (a : s0 .A)
  : TargetSliceState
  ≔ (
  A ≔ s0 .A,
  B ≔ s1 .A,
  R ≔ s2 .A,
  Af ≔ s0 .Af,
  Bf ≔ s1 .Af,
  Rf ≔ s2 .Af,
  a ≔ a)

def pi_right_value (s0 s1 : PiState) (s2 : Br PiState s0 s1)
  (f : PiType s0)
  : PiType s1
  ≔ b ↦
  let u ≔ slice_choose (pi_source_state s0 s1 s2 b) in
  (s2 .Pf (u .snd)) .trr (f (u .fst))

def pi_right (s0 s1 : PiState) (s2 : Br PiState s0 s1) (f : PiType s0)
  : Pair (PiType s1) (g ↦ rel PiType s2 f g)
  ≔
  let g ≔ pi_right_value s0 s1 s2 f in
  (g,
   i ⤇
     let b ≔ i.1 in
     let s ≔ pi_source_state s0 s1 s2 b in
     let u : Slice s ≔ (i.0, i.2) in
     let v ≔ slice_choose s in
     let t ≔ slice_hereditary s in
     let p ≔ (rel t .id u v) .centre in
     let H : (z : Slice s) → isFibrant (s2 .P (z .snd) (f (z .fst)) (g b))
       ≔ z ↦ (s2 .Pf (z .snd)) .id (f (z .fst)) (g b) in
     rel H p .trl ((s2 .Pf (v .snd)) .liftr (f (v .fst))))

def pi_left_value (s0 s1 : PiState) (s2 : Br PiState s0 s1) (g : PiType s1)
  : PiType s0
  ≔ a ↦
  let v ≔ target_slice_choose (pi_target_state s0 s1 s2 a) in
  (s2 .Pf (v .snd)) .trl (g (v .fst))

def pi_left (s0 s1 : PiState) (s2 : Br PiState s0 s1) (g : PiType s1)
  : Pair (PiType s0) (f ↦ rel PiType s2 f g)
  ≔
  let f ≔ pi_left_value s0 s1 s2 g in
  (f,
   i ⤇
     let a ≔ i.0 in
     let s ≔ pi_target_state s0 s1 s2 a in
     let u : TargetSlice s ≔ (i.1, i.2) in
     let v ≔ target_slice_choose s in
     let t ≔ target_slice_hereditary s in
     let p ≔ (rel t .id u v) .centre in
     let H
       : (z : TargetSlice s)
         → isFibrant (s2 .P (z .snd) (f a) (g (z .fst)))
       ≔ z ↦ (s2 .Pf (z .snd)) .id (f a) (g (z .fst)) in
     rel H p .trl ((s2 .Pf (v .snd)) .liftl (g (v .fst))))

def pi_child (s0 s1 : PiState) (s2 : Br PiState s0 s1) (f : PiType s0)
  (g : PiType s1)
  : PiState
  ≔ (
  A ≔ Inputs (s0 .A) (s1 .A) (s2 .A),
  P ≔ z ↦ s2 .P (z .snd) (f (z .fst .fst)) (g (z .fst .snd)),
  Af ≔ fibrant_inputs (s0 .A) (s1 .A) (s2 .A) (s0 .Af) (s1 .Af) (s2 .Af),
  Pf ≔ z ↦ (s2 .Pf (z .snd)) .id (f (z .fst .fst)) (g (z .fst .snd)))

def pi_child_eqv (s0 s1 : PiState) (s2 : Br PiState s0 s1) (f : PiType s0)
  (g : PiType s1)
  : Eqv (PiType (pi_child s0 s1 s2 f g)) (rel PiType s2 f g)
  ≔ pi_bridge_eqv (s0 .A) (s1 .A) (s2 .A) (s0 .P) (s1 .P) (s2 .P) f g

def pi_presentation : ClosedLiftPresentation PiState PiType ≔ [
| .right.p ↦ pi_right
| .left.p ↦ pi_left
| .next.p ↦ s0 s1 s2 f g ↦ (
    pi_child s0 s1 s2 f g,
    pi_child_eqv s0 s1 s2 f g)]

def fibrant_pi (A : Type) (P : A → Type) (f : isFibrant A)
  (g : (a : A) → isFibrant (P a))
  : isFibrant (Pi A P)
  ≔ fibrant_presented PiState PiType pi_presentation
      (A ≔ A, P ≔ P, Af ≔ f, Pf ≔ g)
