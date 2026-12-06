import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "../foundations/inverse"
import "boundary_tower"
import "boundary_rep"
import "dependent_boundary"

{` Identify the exact fibre of the first projection with the dependent
code, not just with a type mapping to the full witness. `}
def fst_fibre_round (X : Type) (P : X → Type) (x v : X) (w : P x)
  (p : eq X x v)
  : eq (Fibre (Pair X P) X (z ↦ z .fst) v)
      ((v, outer.tr X P x v p w), rfl.) ((x, w), p)
  ≔ match p [ rfl. ↦ rfl. ]

def fst_fibre_eqv (X : Type) (P : X → Type) (v : X)
  : Eqv (P v) (Fibre (Pair X P) X (z ↦ z .fst) v)
  ≔ (
  to ≔ w ↦ ((v, w), rfl.),
  fro ≔ q ↦ outer.tr X P (q .fst .fst) v (q .snd) (q .fst .snd),
  fro_to ≔ w ↦ rfl.,
  to_fro ≔ q ↦ fst_fibre_round X P (q .fst .fst) v (q .fst .snd) (q .snd),
  to_fro_to ≔ w ↦ rfl.)

def eq_source_eqv (X : Type) (x y v : X) (p : eq X x y)
  : Eqv (eq X y v) (eq X x v)
  ≔ match p [ rfl. ↦ id_eqv (eq X x v) ]

def over_code_fibre (G H : Family) (m : FamMap G H) (d : OverSplit G H m)
  (s : G .base) (v : H .fibre (m .base s))
  : Eqv (d .code s v)
      (Fibre (G .fibre s) (H .fibre (m .base s)) (m .fibre s) v)
  ≔
  let Z ≔ G .fibre s in
  let X ≔ H .fibre (m .base s) in
  let P ≔ d .code s in
  let Y ≔ Pair X P in
  let e ≔ d .equiv s in
  let U ≔ Fibre Z X (m .fibre s) v in
  let V ≔ Fibre Y X (y ↦ y .fst) v in
  let E
    ≔ sigma_eqv Z Y (z ↦ eq X (m .fibre s z) v) (y ↦ eq X (y .fst) v) e
        (z ↦ eq_source_eqv X (e .to z .fst) (m .fibre s z) v (d .first s z))
    in
  compose_eqv (P v) V U (fst_fibre_eqv X P v) (inverse_eqv U V E)

{` A dependent section over a chosen first section. Path requests carry
their changed first value explicitly. These eliminators act on an
already supplied section and make no guarded recursion claim. `}
def FirstSection (G H : Family) (m : FamMap G H) : Type
  ≔ (s : G .base) → H .fibre (m .base s)

def CodeSection (G H : Family) (m : FamMap G H) (d : OverSplit G H m)
  (f : FirstSection G H m)
  : Type
  ≔ (s : G .base) → d .code s (f s)

def PathSection (G H : Family) (m : FamMap G H) (d : OverSplit G H m)
  (f : FirstSection G H m)
  : Type
  ≔ (s : G .base) (v : H .fibre (m .base s)) →
    eq (H .fibre (m .base s)) (f s) v
    → d .code s v

def path_section (G H : Family) (m : FamMap G H) (d : OverSplit G H m)
  (f : FirstSection G H m) (c : CodeSection G H m d f)
  : PathSection G H m d f
  ≔ s v p ↦ match p [ rfl. ↦ c s ]

def restrict_path_section (G H : Family) (m : FamMap G H)
  (d : OverSplit G H m) (f : FirstSection G H m)
  (c : PathSection G H m d f)
  : CodeSection G H m d f
  ≔ s ↦ c s (f s) rfl.

def SplitSection (G H : Family) (m : FamMap G H) (d : OverSplit G H m)
  : Type
  ≔ Pair (FirstSection G H m) (CodeSection G H m d)

def section_join (G H : Family) (m : FamMap G H) (d : OverSplit G H m)
  (c : SplitSection G H m d)
  : FillAt zero. G
  ≔ s ↦ d .equiv s .fro (c .fst s, c .snd s)

def section_first (G H : Family) (m : FamMap G H) (z : FillAt zero. G)
  : FirstSection G H m
  ≔ s ↦ m .fibre s (z s)

def section_unjoin (G H : Family) (m : FamMap G H) (d : OverSplit G H m)
  (z : FillAt zero. G)
  : SplitSection G H m d
  ≔ (
  section_first G H m z,
  s ↦
    let t ≔ d .equiv s .to (z s) in
    outer.tr (H .fibre (m .base s)) (d .code s) (t .fst) (m .fibre s (z s))
      (d .first s (z s)) (t .snd))

{` Pointwise round trip of the entire witness, including the fresh
observations, not just a round trip on the first projection. `}
def pair_transport_eq (X : Type) (P : X → Type) (t : Pair X P) (v : X)
  (p : eq X (t .fst) v)
  : eq (Pair X P) t (v, outer.tr X P (t .fst) v p (t .snd))
  ≔ match p [ rfl. ↦ rfl. ]

def section_join_round (G H : Family) (m : FamMap G H)
  (d : OverSplit G H m) (z : FillAt zero. G) (s : G .base)
  : eq (G .fibre s) (section_join G H m d (section_unjoin G H m d z) s)
      (z s)
  ≔
  let X ≔ H .fibre (m .base s) in
  let P ≔ d .code s in
  let Y ≔ Pair X P in
  let e ≔ d .equiv s in
  let t ≔ e .to (z s) in
  let p ≔ d .first s (z s) in
  let v ≔ m .fibre s (z s) in
  let w : Y ≔ (v, outer.tr X P (t .fst) v p (t .snd)) in
  eq.cat (G .fibre s) (e .fro w) (e .fro t) (z s)
    (outer.ap Y (G .fibre s) (e .fro) w t
       (eq.inv Y t w (pair_transport_eq X P t v p))) (e .fro_to (z s))
