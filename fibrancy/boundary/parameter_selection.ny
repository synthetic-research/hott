import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../comparison/backward_specs"
import "uniform_selection"
import "boundary_tower"
import "boundary_decoration"

{` Lift dependent parameters over an actual prescribed boundary. The
second grid is indexed by the entire fixed first grid. `}
def param_map_n (n : Dim) (G : Family) (I J : G .base → Type)
  (f : (s : G .base) → I s → J s) (r : (boundary_n n G) .base)
  : ParameterAt n G I r → ParameterAt n G J r
  ≔ match n [
| zero. ↦ f r
| suc. k ↦
    let g ≔ param_map_n k G I J f in
    a ↦ (
      g (r .s0) (a .fst),
      (g (r .s1) (a .snd .fst), rel g (r .s2) (a .snd .snd)))]

def ParamLift (n : Dim) (G : Family) (I : G .base → Type)
  (J : (s : G .base) → I s → Type) (r : (boundary_n n G) .base)
  (a : ParameterAt n G I r)
  : Type
  ≔ match n [
| zero. ↦ J r a
| suc. k ↦
    let P ≔ ParamLift k G I J in
    Pair (P (r .s0) (a .fst))
      (u ↦
       Pair (P (r .s1) (a .snd .fst)) (v ↦ rel P (r .s2) (a .snd .snd) u v))]

def param_lift_contr (n : Dim) (G : Family) (I : G .base → Type)
  (J : (s : G .base) → I s → Type)
  (c : (s : G .base) (a : I s) → Contr (J s a))
  (r : (boundary_n n G) .base) (a : ParameterAt n G I r)
  : Contr (ParamLift n G I J r a)
  ≔ match n [
| zero. ↦ c r a
| suc. k ↦
    let P ≔ ParamLift k G I J in
    let C ≔ param_lift_contr k G I J c in
    let U ≔ P (r .s0) (a .fst) in
    let V ≔ P (r .s1) (a .snd .fst) in
    let R ≔ rel P (r .s2) (a .snd .snd) in
    let c0 ≔ C (r .s0) (a .fst) in
    let c1 ≔ C (r .s1) (a .snd .fst) in
    let c2 ≔ rel C (r .s2) (a .snd .snd) in
    sigma_contr U (u ↦ Pair V (v ↦ R u v)) c0
      (u ↦
       sigma_contr V (v ↦ R u v) c1 (v ↦ contr_bridge U V R c0 c1 c2 u v))]

def param_lift_section (n : Dim) (G : Family) (I : G .base → Type)
  (J : (s : G .base) → I s → Type) (f : (s : G .base) (a : I s) → J s a)
  (r : (boundary_n n G) .base) (a : ParameterAt n G I r)
  : ParamLift n G I J r a
  ≔ match n [
| zero. ↦ f r a
| suc. k ↦
    let h ≔ param_lift_section k G I J f in
    (h (r .s0) (a .fst),
     (h (r .s1) (a .snd .fst), rel h (r .s2) (a .snd .snd)))]

def param_lift_over (n : Dim) (G : Family) (B I : G .base → Type)
  (J : (s : G .base) → I s → Type) (f : (s : G .base) → B s → I s)
  (g : (s : G .base) (b : B s) → J s (f s b)) (r : (boundary_n n G) .base)
  (b : ParameterAt n G B r)
  : ParamLift n G I J r (param_map_n n G B I f r b)
  ≔ match n [
| zero. ↦ g r b
| suc. k ↦
    let h ≔ param_lift_over k G B I J f g in
    (h (r .s0) (b .fst),
     (h (r .s1) (b .snd .fst), rel h (r .s2) (b .snd .snd)))]

def param_lift_map (n : Dim) (G : Family) (I K : G .base → Type)
  (J : (s : G .base) → I s → Type)
  (f : (s : G .base) (a : I s) → J s a → K s) (r : (boundary_n n G) .base)
  (a : ParameterAt n G I r) (u : ParamLift n G I J r a)
  : ParameterAt n G K r
  ≔ match n [
| zero. ↦ f r a u
| suc. k ↦
    let h ≔ param_lift_map k G I K J f in
    (h (r .s0) (a .fst) (u .fst),
     (h (r .s1) (a .snd .fst) (u .snd .fst),
      rel h (r .s2) (a .snd .snd) (u .snd .snd)))]

{` Equalities in a packed cell are glued from the compatible three
components, not from two unrelated endpoint paths. `}
def packed_cell_path (A0 A1 : Type) (A2 : Br Type A0 A1) (x0 y0 : A0)
  (x1 y1 : A1) (x2 : A2 x0 x1) (y2 : A2 y0 y1) (p0 : eq A0 x0 y0)
  (p1 : eq A1 x1 y1) (p2 : Br eq A2 x2 y2 p0 p1)
  : eq (Pair A0 (u ↦ Pair A1 (v ↦ A2 u v))) (x0, (x1, x2)) (y0, (y1, y2))
  ≔ match p2 [ rfl. ⤇ rfl. ]

def param_lift_projection (n : Dim) (G : Family) (I K : G .base → Type)
  (J : (s : G .base) → I s → Type)
  (f : (s : G .base) (a : I s) → J s a → K s)
  (g : (s : G .base) → K s → I s)
  (h : (s : G .base) (a : I s) (u : J s a) → eq (I s) (g s (f s a u)) a)
  (r : (boundary_n n G) .base) (a : ParameterAt n G I r)
  (u : ParamLift n G I J r a)
  : eq (ParameterAt n G I r)
      (param_map_n n G K I g r (param_lift_map n G I K J f r a u)) a
  ≔ match n [
| zero. ↦ h r a u
| suc. k ↦
    let P ≔ ParameterAt k G I in
    let l ≔ param_lift_projection k G I K J f g h in
    let v
      ≔ param_map_n (suc. k) G K I g r
          (param_lift_map (suc. k) G I K J f r a u) in
    packed_cell_path (P (r .s0)) (P (r .s1)) (rel P (r .s2)) (v .fst)
      (a .fst) (v .snd .fst) (a .snd .fst) (v .snd .snd) (a .snd .snd)
      (l (r .s0) (a .fst) (u .fst)) (l (r .s1) (a .snd .fst) (u .snd .fst))
      (rel l (r .s2) (a .snd .snd) (u .snd .snd))]

{` The required and selected lifts recover the corresponding pointwise
sections, including their higher action. `}
def param_lift_over_map_law (n : Dim) (G : Family) (B I K : G .base → Type)
  (J : (s : G .base) → I s → Type) (f : (s : G .base) → B s → I s)
  (g : (s : G .base) (b : B s) → J s (f s b))
  (h : (s : G .base) (a : I s) → J s a → K s) (r : (boundary_n n G) .base)
  (b : ParameterAt n G B r)
  : eq (ParameterAt n G K r)
      (param_lift_map n G I K J h r (param_map_n n G B I f r b)
         (param_lift_over n G B I J f g r b))
      (param_map_n n G B K (s b ↦ h s (f s b) (g s b)) r b)
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let P ≔ ParameterAt k G K in
    let l ≔ param_lift_over_map_law k G B I K J f g h in
    let u
      ≔ param_lift_map (suc. k) G I K J h r
          (param_map_n (suc. k) G B I f r b)
          (param_lift_over (suc. k) G B I J f g r b) in
    let v ≔ param_map_n (suc. k) G B K (s b ↦ h s (f s b) (g s b)) r b in
    packed_cell_path (P (r .s0)) (P (r .s1)) (rel P (r .s2)) (u .fst)
      (v .fst) (u .snd .fst) (v .snd .fst) (u .snd .snd) (v .snd .snd)
      (l (r .s0) (b .fst)) (l (r .s1) (b .snd .fst))
      (rel l (r .s2) (b .snd .snd))]

def param_lift_section_map_law (n : Dim) (G : Family)
  (I K : G .base → Type) (J : (s : G .base) → I s → Type)
  (g : (s : G .base) (a : I s) → J s a)
  (h : (s : G .base) (a : I s) → J s a → K s) (r : (boundary_n n G) .base)
  (a : ParameterAt n G I r)
  : eq (ParameterAt n G K r)
      (param_lift_map n G I K J h r a (param_lift_section n G I J g r a))
      (param_map_n n G I K (s a ↦ h s a (g s a)) r a)
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let P ≔ ParameterAt k G K in
    let l ≔ param_lift_section_map_law k G I K J g h in
    let u
      ≔ param_lift_map (suc. k) G I K J h r a
          (param_lift_section (suc. k) G I J g r a) in
    let v ≔ param_map_n (suc. k) G I K (s a ↦ h s a (g s a)) r a in
    packed_cell_path (P (r .s0)) (P (r .s1)) (rel P (r .s2)) (u .fst)
      (v .fst) (u .snd .fst) (v .snd .fst) (u .snd .snd) (v .snd .snd)
      (l (r .s0) (a .fst)) (l (r .s1) (a .snd .fst))
      (rel l (r .s2) (a .snd .snd))]
