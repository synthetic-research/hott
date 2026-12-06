import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "../comparison/tower_lifts"

{` A section of actual pointwise witnesses. No target witness or
higher filler is included in its shape. `}
def SectionShape (G : Family) : Type ≔ sig (
  I : Type,
  state : I → G .base )

def SectionValue (G : Family) (s : SectionShape G) : Type
  ≔ (i : s .I) → G .fibre (s .state i)

def SectionFamily (G : Family) : Family ≔ (
  base ≔ SectionShape G,
  fibre ≔ SectionValue G)

def SourceInput (I0 I1 : Type) (R : Br Type I0 I1) (b : I1) : Type
  ≔ Pair I0 (a ↦ R a b)

def TargetInput (I0 I1 : Type) (R : Br Type I0 I1) (a : I0) : Type
  ≔ Pair I1 (b ↦ R a b)

def RightLiftAt (G : Family) (s0 s1 : G .base) (s2 : Br (G .base) s0 s1)
  : Type
  ≔ (a : G .fibre s0) → Pair (G .fibre s1) (b ↦ rel (G .fibre) s2 a b)

def LeftLiftAt (G : Family) (s0 s1 : G .base) (s2 : Br (G .base) s0 s1)
  : Type
  ≔ (b : G .fibre s1) → Pair (G .fibre s0) (a ↦ rel (G .fibre) s2 a b)

{` The right lift picks one related source input for every target
input, then uses pointwise lifting. Contractibility of the whole
source-input fibre aligns the bridge at every actual source input. `}
def section_right_point (G : Family) (l : LiftOps (G .base) (G .fibre))
  (s0 s1 : SectionShape G) (s2 : Br (SectionShape G) s0 s1) (b : s1 .I)
  (u : SourceInput (s0 .I) (s1 .I) (s2 .I) b)
  : RightLiftAt G (s0 .state (u .fst)) (s1 .state b) (s2 .state (u .snd))
  ≔ l .right (s0 .state (u .fst)) (s1 .state b) (s2 .state (u .snd))

def section_right_value (G : Family) (l : LiftOps (G .base) (G .fibre))
  (s0 s1 : SectionShape G) (s2 : Br (SectionShape G) s0 s1)
  (c : (b : s1 .I) → Contr (SourceInput (s0 .I) (s1 .I) (s2 .I) b))
  (f : SectionValue G s0)
  : SectionValue G s1
  ≔ b ↦
  let u ≔ c b .centre in
  section_right_point G l s0 s1 s2 b u (f (u .fst)) .fst

def section_right (G : Family) (l : LiftOps (G .base) (G .fibre))
  (s0 s1 : SectionShape G) (s2 : Br (SectionShape G) s0 s1)
  (c : (b : s1 .I) → Contr (SourceInput (s0 .I) (s1 .I) (s2 .I) b))
  : RightLiftAt (SectionFamily G) s0 s1 s2
  ≔ f ↦ (
  section_right_value G l s0 s1 s2 c f,
  i ⤇
    let b ≔ i.1 in
    let u ≔ c b .centre in
    let v : SourceInput (s0 .I) (s1 .I) (s2 .I) b ≔ (i.0, i.2) in
    let g ≔ section_right_value G l s0 s1 s2 c f in
    let P : SourceInput (s0 .I) (s1 .I) (s2 .I) b → Type
      ≔ a ↦ rel (G .fibre) (s2 .state (a .snd)) (f (a .fst)) (g b) in
    outer.tr (SourceInput (s0 .I) (s1 .I) (s2 .I) b) P u v
      (eq.inv (SourceInput (s0 .I) (s1 .I) (s2 .I) b) v u (c b .contract v))
      (section_right_point G l s0 s1 s2 b u (f (u .fst)) .snd))

def section_left_point (G : Family) (l : LiftOps (G .base) (G .fibre))
  (s0 s1 : SectionShape G) (s2 : Br (SectionShape G) s0 s1) (a : s0 .I)
  (u : TargetInput (s0 .I) (s1 .I) (s2 .I) a)
  : LeftLiftAt G (s0 .state a) (s1 .state (u .fst)) (s2 .state (u .snd))
  ≔ l .left (s0 .state a) (s1 .state (u .fst)) (s2 .state (u .snd))

def section_left_value (G : Family) (l : LiftOps (G .base) (G .fibre))
  (s0 s1 : SectionShape G) (s2 : Br (SectionShape G) s0 s1)
  (c : (a : s0 .I) → Contr (TargetInput (s0 .I) (s1 .I) (s2 .I) a))
  (g : SectionValue G s1)
  : SectionValue G s0
  ≔ a ↦
  let u ≔ c a .centre in
  section_left_point G l s0 s1 s2 a u (g (u .fst)) .fst

def section_left (G : Family) (l : LiftOps (G .base) (G .fibre))
  (s0 s1 : SectionShape G) (s2 : Br (SectionShape G) s0 s1)
  (c : (a : s0 .I) → Contr (TargetInput (s0 .I) (s1 .I) (s2 .I) a))
  : LeftLiftAt (SectionFamily G) s0 s1 s2
  ≔ g ↦ (
  section_left_value G l s0 s1 s2 c g,
  i ⤇
    let a ≔ i.0 in
    let u ≔ c a .centre in
    let v : TargetInput (s0 .I) (s1 .I) (s2 .I) a ≔ (i.1, i.2) in
    let f ≔ section_left_value G l s0 s1 s2 c g in
    let P : TargetInput (s0 .I) (s1 .I) (s2 .I) a → Type
      ≔ b ↦ rel (G .fibre) (s2 .state (b .snd)) (f a) (g (b .fst)) in
    outer.tr (TargetInput (s0 .I) (s1 .I) (s2 .I) a) P u v
      (eq.inv (TargetInput (s0 .I) (s1 .I) (s2 .I) a) v u (c a .contract v))
      (section_left_point G l s0 s1 s2 a u (g (u .fst)) .snd))

{` Distribute a boundary over a section, carrying both prescribed
endpoint sections into the pointwise boundary state. `}
def section_boundary_shape (G : Family)
  (r : BoundaryBase (SectionFamily G))
  : SectionShape (boundary_family G)
  ≔ (
  I ≔ Inputs (r .s0 .I) (r .s1 .I) (r .s2 .I),
  state ≔ i ↦ (
    s0 ≔ r .s0 .state (i .fst .fst),
    s1 ≔ r .s1 .state (i .fst .snd),
    s2 ≔ r .s2 .state (i .snd),
    z0 ≔ r .z0 (i .fst .fst),
    z1 ≔ r .z1 (i .fst .snd)))

def section_boundary_rep (G : Family)
  : Rep (boundary_family (SectionFamily G))
      (SectionFamily (boundary_family G))
  ≔ (
  base ≔ section_boundary_shape G,
  fibre ≔ r ↦ (
    to ≔ f ↦ i ⤇ f ((i.0, i.1), i.2),
    fro ≔ g ↦ i ↦ g (i .snd),
    fro_to ≔ f ↦ rfl.,
    to_fro ≔ g ↦ rfl.,
    to_fro_to ≔ f ↦ rfl.))

def section_rep_n (n : Dim) (G : Family)
  : Rep (boundary_n n (SectionFamily G)) (SectionFamily (boundary_n n G))
  ≔ match n [
| zero. ↦ rep_id (SectionFamily G)
| suc. k ↦
    rep_compose (boundary_family (boundary_n k (SectionFamily G)))
      (boundary_family (SectionFamily (boundary_n k G)))
      (SectionFamily (boundary_family (boundary_n k G)))
      (rep_boundary (boundary_n k (SectionFamily G))
         (SectionFamily (boundary_n k G)) (section_rep_n k G))
      (section_boundary_rep (boundary_n k G))]

{` Full fibrewise representations pull a lift back without replacing
the actual prescribed witness by a chosen one. Only the given endpoint
is corrected by outer equality. `}
def rep_right_at (G H : Family) (u : Rep G H) (s0 s1 : G .base)
  (s2 : Br (G .base) s0 s1)
  (l : RightLiftAt H (u .base s0) (u .base s1) (rel (u .base) s2))
  : RightLiftAt G s0 s1 s2
  ≔ a ↦
  let e0 ≔ u .fibre s0 in
  let e1 ≔ u .fibre s1 in
  let w ≔ l (e0 .fro a) in
  let b ≔ e1 .to (w .fst) in
  (b,
   outer.tr (G .fibre s0) (x ↦ rel (G .fibre) s2 x b) (e0 .to (e0 .fro a))
     a (e0 .to_fro a) ((rel (u .fibre) s2) .to (w .snd)))

def rep_left_at (G H : Family) (u : Rep G H) (s0 s1 : G .base)
  (s2 : Br (G .base) s0 s1)
  (l : LeftLiftAt H (u .base s0) (u .base s1) (rel (u .base) s2))
  : LeftLiftAt G s0 s1 s2
  ≔ b ↦
  let e0 ≔ u .fibre s0 in
  let e1 ≔ u .fibre s1 in
  let w ≔ l (e1 .fro b) in
  let a ≔ e0 .to (w .fst) in
  (a,
   outer.tr (G .fibre s1) (y ↦ rel (G .fibre) s2 a y) (e1 .to (e1 .fro b))
     b (e1 .to_fro b) ((rel (u .fibre) s2) .to (w .snd)))
