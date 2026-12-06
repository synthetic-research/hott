import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../foundations/inverse"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "hereditary_presentation"
import "section_lifts"

{` The entire source slice of a fibrant relation is a new state,
not merely the chosen source point. `}
def SliceState : Type ≔ sig (
  A : Type,
  B : Type,
  R : Br Type A B,
  Af : isFibrant A,
  Bf : isFibrant B,
  Rf : Br isFibrant R Af Bf,
  b : B )

def Slice (s : SliceState) : Type ≔ SourceInput (s .A) (s .B) (s .R) (s .b)

def slice_choose (s : SliceState) : Slice s ≔ (
  s .Rf .trl (s .b),
  s .Rf .liftl (s .b))

def slice_child (s0 s1 : SliceState) (s2 : Br SliceState s0 s1)
  (u : Slice s0) (v : Slice s1)
  : SliceState
  ≔ (
  A ≔ s2 .A (u .fst) (v .fst),
  B ≔ s2 .B (s0 .b) (s1 .b),
  R ≔ sym (s2 .R) (u .snd) (v .snd),
  Af ≔ s2 .Af .id (u .fst) (v .fst),
  Bf ≔ s2 .Bf .id (s0 .b) (s1 .b),
  Rf ≔ sym (s2 .Rf) .id.1 (u .snd) (v .snd),
  b ≔ s2 .b)

def slice_child_eqv (s0 s1 : SliceState) (s2 : Br SliceState s0 s1)
  (u : Slice s0) (v : Slice s1)
  : Eqv (Slice (slice_child s0 s1 s2 u v)) (rel Slice s2 u v)
  ≔ (
  to ≔ z ↦ (z .fst, sym (z .snd)),
  fro ≔ z ↦ (z .fst, sym (z .snd)),
  fro_to ≔ z ↦ rfl.,
  to_fro ≔ z ↦ rfl.,
  to_fro_to ≔ z ↦ rfl.)

def slice_presentation : ClosedPresentation SliceState Slice ≔ [
| .choose ↦ slice_choose
| .next.p ↦ s0 s1 s2 u v ↦ (
    slice_child s0 s1 s2 u v,
    slice_child_eqv s0 s1 s2 u v)]

def slice_hereditary (s : SliceState) : Hereditary (Slice s)
  ≔ hereditary_presented SliceState Slice slice_presentation s

{` Dual construction with the source endpoint held fixed. `}
def TargetSliceState : Type ≔ sig (
  A : Type,
  B : Type,
  R : Br Type A B,
  Af : isFibrant A,
  Bf : isFibrant B,
  Rf : Br isFibrant R Af Bf,
  a : A )

def TargetSlice (s : TargetSliceState) : Type
  ≔ TargetInput (s .A) (s .B) (s .R) (s .a)

def target_slice_choose (s : TargetSliceState) : TargetSlice s ≔ (
  s .Rf .trr (s .a),
  s .Rf .liftr (s .a))

def target_slice_child (s0 s1 : TargetSliceState)
  (s2 : Br TargetSliceState s0 s1) (u : TargetSlice s0)
  (v : TargetSlice s1)
  : TargetSliceState
  ≔ (
  A ≔ s2 .A (s0 .a) (s1 .a),
  B ≔ s2 .B (u .fst) (v .fst),
  R ≔ sym (s2 .R) (u .snd) (v .snd),
  Af ≔ s2 .Af .id (s0 .a) (s1 .a),
  Bf ≔ s2 .Bf .id (u .fst) (v .fst),
  Rf ≔ sym (s2 .Rf) .id.1 (u .snd) (v .snd),
  a ≔ s2 .a)

def target_slice_child_eqv (s0 s1 : TargetSliceState)
  (s2 : Br TargetSliceState s0 s1) (u : TargetSlice s0)
  (v : TargetSlice s1)
  : Eqv (TargetSlice (target_slice_child s0 s1 s2 u v))
      (rel TargetSlice s2 u v)
  ≔ (
  to ≔ z ↦ (z .fst, sym (z .snd)),
  fro ≔ z ↦ (z .fst, sym (z .snd)),
  fro_to ≔ z ↦ rfl.,
  to_fro ≔ z ↦ rfl.,
  to_fro_to ≔ z ↦ rfl.)

def target_slice_presentation
  : ClosedPresentation TargetSliceState TargetSlice
  ≔ [
| .choose ↦ target_slice_choose
| .next.p ↦ s0 s1 s2 u v ↦ (
    target_slice_child s0 s1 s2 u v,
    target_slice_child_eqv s0 s1 s2 u v)]

def target_slice_hereditary (s : TargetSliceState)
  : Hereditary (TargetSlice s)
  ≔ hereditary_presented TargetSliceState TargetSlice
      target_slice_presentation s
