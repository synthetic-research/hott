import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/inverse"
import "../comparison/backward_specs"
import "../comparison/backward"
import "backward_direction_fill"
import "backward_cross_child"

{` Fixed-A selections at each cell. Unlike BackwardChoice, the A-input is
a parameter, not part of the freely varying selection. Checked in XVI. `}

def BackwardChoiceParam : Type ≔ sig (
  spec : BackwardSpecState,
  a : BackwardSpecAInput spec )

def BackwardChoiceFibre (p : BackwardChoiceParam) : Type
  ≔ Pair
      (Fibre (p .spec .s0 .B) (p .spec .s0 .A) (p .spec .s0 .e .fro)
         (p .a .fst))
      (x ↦
       Fibre (p .spec .s1 .B) (p .spec .s1 .A) (p .spec .s1 .e .fro)
         (p .a .snd))

def backward_choice_fibre_contr (p : BackwardChoiceParam)
  : Contr (BackwardChoiceFibre p)
  ≔
  let U
    ≔ Fibre (p .spec .s0 .B) (p .spec .s0 .A) (p .spec .s0 .e .fro)
        (p .a .fst) in
  let V
    ≔ Fibre (p .spec .s1 .B) (p .spec .s1 .A) (p .spec .s1 .e .fro)
        (p .a .snd) in
  sigma_contr U (x ↦ V)
    (eqv_fibre (p .spec .s0 .B) (p .spec .s0 .A)
       (inverse_eqv (p .spec .s0 .A) (p .spec .s0 .B) (p .spec .s0 .e))
       (p .a .fst))
    (x ↦
     eqv_fibre (p .spec .s1 .B) (p .spec .s1 .A)
       (inverse_eqv (p .spec .s1 .A) (p .spec .s1 .B) (p .spec .s1 .e))
       (p .a .snd))

def backward_choice_from_fibre (p : BackwardChoiceParam)
  (u : BackwardChoiceFibre p)
  : BackwardChoice (p .spec)
  ≔ (
  a ≔ p .a,
  b ≔ (u .fst .fst, u .snd .fst),
  p0 ≔ u .fst .snd,
  p1 ≔ u .snd .snd)

def backward_choice_fibre_selected (p : BackwardChoiceParam)
  : BackwardChoiceFibre p
  ≔ (
  (p .spec .s0 .e .to (p .a .fst), p .spec .s0 .e .fro_to (p .a .fst)),
  (p .spec .s1 .e .to (p .a .snd), p .spec .s1 .e .fro_to (p .a .snd)))

def backward_choice_fibre_selected_law (p : BackwardChoiceParam)
  : eq (BackwardChoice (p .spec))
      (backward_choice_from_fibre p (backward_choice_fibre_selected p))
      (backward_choice_selected (p .spec) (p .a))
  ≔ rfl.

def BackwardChoiceRowParam : Type ≔ sig (
  p0 : BackwardChoiceParam,
  p1 : BackwardChoiceParam,
  p2 : Br BackwardChoiceParam p0 p1 )

def BackwardChoiceRow (r : BackwardChoiceRowParam) : Type
  ≔ Pair (BackwardChoiceFibre (r .p0))
      (u ↦
       Pair (BackwardChoiceFibre (r .p1))
         (v ↦ Br BackwardChoiceFibre (r .p2) u v))

def backward_choice_row_contr (r : BackwardChoiceRowParam)
  : Contr (BackwardChoiceRow r)
  ≔
  let U ≔ BackwardChoiceFibre (r .p0) in
  let V ≔ BackwardChoiceFibre (r .p1) in
  let R ≔ rel BackwardChoiceFibre (r .p2) in
  let c0 ≔ backward_choice_fibre_contr (r .p0) in
  let c1 ≔ backward_choice_fibre_contr (r .p1) in
  let c2 ≔ rel backward_choice_fibre_contr (r .p2) in
  sigma_contr U (u ↦ Pair V (v ↦ R u v)) c0
    (u ↦ sigma_contr V (v ↦ R u v) c1 (v ↦ contr_bridge U V R c0 c1 c2 u v))

def backward_choice_row_selected (r : BackwardChoiceRowParam)
  : BackwardChoiceRow r
  ≔ (
  backward_choice_fibre_selected (r .p0),
  (backward_choice_fibre_selected (r .p1),
   rel backward_choice_fibre_selected (r .p2)))

def BackwardChoiceGrid (r0 r1 : BackwardChoiceRowParam)
  (r2 : Br BackwardChoiceRowParam r0 r1)
  : Type
  ≔ Pair (BackwardChoiceRow r0)
      (u ↦ Pair (BackwardChoiceRow r1) (v ↦ Br BackwardChoiceRow r2 u v))

def backward_choice_grid_contr (r0 r1 : BackwardChoiceRowParam)
  (r2 : Br BackwardChoiceRowParam r0 r1)
  : Contr (BackwardChoiceGrid r0 r1 r2)
  ≔
  let U ≔ BackwardChoiceRow r0 in
  let V ≔ BackwardChoiceRow r1 in
  let R ≔ rel BackwardChoiceRow r2 in
  let c0 ≔ backward_choice_row_contr r0 in
  let c1 ≔ backward_choice_row_contr r1 in
  let c2 ≔ rel backward_choice_row_contr r2 in
  sigma_contr U (u ↦ Pair V (v ↦ R u v)) c0
    (u ↦ sigma_contr V (v ↦ R u v) c1 (v ↦ contr_bridge U V R c0 c1 c2 u v))

def backward_choice_grid_selected (r0 r1 : BackwardChoiceRowParam)
  (r2 : Br BackwardChoiceRowParam r0 r1)
  : BackwardChoiceGrid r0 r1 r2
  ≔ (
  backward_choice_row_selected r0,
  (backward_choice_row_selected r1, rel backward_choice_row_selected r2))

def backward_choice_grid_path (r0 r1 : BackwardChoiceRowParam)
  (r2 : Br BackwardChoiceRowParam r0 r1)
  (u v : BackwardChoiceGrid r0 r1 r2)
  : eq (BackwardChoiceGrid r0 r1 r2) u v
  ≔
  let D ≔ BackwardChoiceGrid r0 r1 r2 in
  let c ≔ backward_choice_grid_contr r0 r1 r2 in
  eq.cat D u (c .centre) v (c .contract u)
    (eq.inv D v (c .centre) (c .contract v))

def BackwardCrossA (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : Type
  ≔ sig (
  a00 : BackwardSpecAInput
          (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r0)),
  a01 : BackwardSpecAInput
          (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r1)),
  a10 : BackwardSpecAInput
          (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r0)),
  a11 : BackwardSpecAInput
          (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r1)),
  a02 : Br BackwardSpecAInput
          (rel backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r2))
          a00 a01,
  a12 : Br BackwardSpecAInput
          (rel backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r2))
          a10 a11,
  a20 : Br BackwardSpecAInput
          (rel backward_forget_boundary ((backward_cross_x0 q0 q1 q2) .r2))
          a00 a10,
  a21 : Br BackwardSpecAInput
          (rel backward_forget_boundary ((backward_cross_x1 q0 q1 q2) .r2))
          a01 a11,
  a22 : BackwardSpecAInput⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2) a02 a12 a20
          a21 )

def BackwardCrossB (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1)
  : Type
  ≔ sig (
  b00 : BackwardSpecBInput
          (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r0)),
  b01 : BackwardSpecBInput
          (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r1)),
  b10 : BackwardSpecBInput
          (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r0)),
  b11 : BackwardSpecBInput
          (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r1)),
  b02 : Br BackwardSpecBInput
          (rel backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r2))
          b00 b01,
  b12 : Br BackwardSpecBInput
          (rel backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r2))
          b10 b11,
  b20 : Br BackwardSpecBInput
          (rel backward_forget_boundary ((backward_cross_x0 q0 q1 q2) .r2))
          b00 b10,
  b21 : Br BackwardSpecBInput
          (rel backward_forget_boundary ((backward_cross_x1 q0 q1 q2) .r2))
          b01 b11,
  b22 : BackwardSpecBInput⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2) b02 b12 b20
          b21 )

def backward_cross_inverse (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1) (b : BackwardCrossB q0 q1 q2)
  : BackwardCrossA q0 q1 q2
  ≔ (
  a00 ≔
    backward_choice_inverse
      (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r0))
      (b .b00),
  a01 ≔
    backward_choice_inverse
      (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r1))
      (b .b01),
  a10 ≔
    backward_choice_inverse
      (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r0))
      (b .b10),
  a11 ≔
    backward_choice_inverse
      (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r1))
      (b .b11),
  a02 ≔
    rel backward_choice_inverse
      (rel backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r2))
      (b .b02),
  a12 ≔
    rel backward_choice_inverse
      (rel backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r2))
      (b .b12),
  a20 ≔
    rel backward_choice_inverse
      (rel backward_forget_boundary ((backward_cross_x0 q0 q1 q2) .r2))
      (b .b20),
  a21 ≔
    rel backward_choice_inverse
      (rel backward_forget_boundary ((backward_cross_x1 q0 q1 q2) .r2))
      (b .b21),
  a22 ≔
    backward_choice_inverse⁽ᵖᵖ⁾ (backward_cross_params q0 q1 q2) (b .b22))

def backward_cross_row0 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1) (a : BackwardCrossA q0 q1 q2)
  : BackwardChoiceRowParam
  ≔ (
  p0 ≔ (
    spec ≔ backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r0),
    a ≔ a .a00),
  p1 ≔ (
    spec ≔ backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r1),
    a ≔ a .a01),
  p2 ≔ (
    spec ≔ rel backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r2),
    a ≔ a .a02))

def backward_cross_row1 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1) (a : BackwardCrossA q0 q1 q2)
  : BackwardChoiceRowParam
  ≔ (
  p0 ≔ (
    spec ≔ backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r0),
    a ≔ a .a10),
  p1 ≔ (
    spec ≔ backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r1),
    a ≔ a .a11),
  p2 ≔ (
    spec ≔ rel backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r2),
    a ≔ a .a12))

def backward_cross_row2 (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1) (a : BackwardCrossA q0 q1 q2)
  : Br BackwardChoiceRowParam (backward_cross_row0 q0 q1 q2 a)
      (backward_cross_row1 q0 q1 q2 a)
  ≔ (
  p0 ≔ (
    spec ≔ rel backward_forget_boundary ((backward_cross_x0 q0 q1 q2) .r2),
    a ≔ a .a20),
  p1 ≔ (
    spec ≔ rel backward_forget_boundary ((backward_cross_x1 q0 q1 q2) .r2),
    a ≔ a .a21),
  p2 ≔ (spec ≔ sym (backward_cross_params q0 q1 q2), a ≔ sym (a .a22)))

def BackwardCrossSelection (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1) (a : BackwardCrossA q0 q1 q2)
  : Type
  ≔ BackwardChoiceGrid (backward_cross_row0 q0 q1 q2 a)
      (backward_cross_row1 q0 q1 q2 a) (backward_cross_row2 q0 q1 q2 a)

def backward_cross_selection_contr (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1) (a : BackwardCrossA q0 q1 q2)
  : Contr (BackwardCrossSelection q0 q1 q2 a)
  ≔ backward_choice_grid_contr (backward_cross_row0 q0 q1 q2 a)
      (backward_cross_row1 q0 q1 q2 a) (backward_cross_row2 q0 q1 q2 a)

def backward_cross_selection_selected (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1) (a : BackwardCrossA q0 q1 q2)
  : BackwardCrossSelection q0 q1 q2 a
  ≔ backward_choice_grid_selected (backward_cross_row0 q0 q1 q2 a)
      (backward_cross_row1 q0 q1 q2 a) (backward_cross_row2 q0 q1 q2 a)

def backward_cross_selection_child (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1) (a : BackwardCrossA q0 q1 q2)
  (g : BackwardCrossSelection q0 q1 q2 a)
  : BackwardSquareState
  ≔
  let r0 ≔ backward_cross_row0 q0 q1 q2 a in
  let r1 ≔ backward_cross_row1 q0 q1 q2 a in
  let r2 ≔ backward_cross_row2 q0 q1 q2 a in
  backward_cross_child_at q0 q1 q2
    (backward_choice_from_fibre (r0 .p0) (g .fst .fst))
    (backward_choice_from_fibre (r0 .p1) (g .fst .snd .fst))
    (backward_choice_from_fibre (r1 .p0) (g .snd .fst .fst))
    (backward_choice_from_fibre (r1 .p1) (g .snd .fst .snd .fst))
    (rel backward_choice_from_fibre (r0 .p2) (g .fst .snd .snd))
    (rel backward_choice_from_fibre (r1 .p2) (g .snd .fst .snd .snd))
    (rel backward_choice_from_fibre (r2 .p0) (g .snd .snd .fst))
    (rel backward_choice_from_fibre (r2 .p1) (g .snd .snd .snd .fst))
    (sym (backward_choice_from_fibre⁽ᵖᵖ⁾ (r2 .p2) (g .snd .snd .snd .snd)))

{` Required selections use reflexivity, with exactly the prescribed B
data. Taking the higher action of this point map keeps the whole
required square coherent. `}
def backward_choice_fibre_required (p : BackwardSpecState)
  (b : BackwardSpecBInput p)
  : BackwardChoiceFibre (spec ≔ p, a ≔ backward_choice_inverse p b)
  ≔ ((b .fst, rfl.), (b .snd, rfl.))

def backward_cross_selection_required (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1) (b : BackwardCrossB q0 q1 q2)
  : BackwardCrossSelection q0 q1 q2 (backward_cross_inverse q0 q1 q2 b)
  ≔ (
  ((backward_choice_fibre_required
      (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r0))
      (b .b00)),
   ((backward_choice_fibre_required
       (backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r1))
       (b .b01)),
    (rel backward_choice_fibre_required
       (rel backward_forget_boundary ((backward_cross_y0 q0 q1 q2) .r2))
       (b .b02)))),
  (((backward_choice_fibre_required
       (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r0))
       (b .b10)),
    ((backward_choice_fibre_required
        (backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r1))
        (b .b11)),
     (rel backward_choice_fibre_required
        (rel backward_forget_boundary ((backward_cross_y1 q0 q1 q2) .r2))
        (b .b12)))),
   ((rel backward_choice_fibre_required
       (rel backward_forget_boundary ((backward_cross_x0 q0 q1 q2) .r2))
       (b .b20)),
    ((rel backward_choice_fibre_required
        (rel backward_forget_boundary ((backward_cross_x1 q0 q1 q2) .r2))
        (b .b21)),
     (sym
        (backward_choice_fibre_required⁽ᵖᵖ⁾
           (backward_cross_params q0 q1 q2) (b .b22)))))))

def backward_cross_selection_path (q0 q1 : BackwardSquareState)
  (q2 : Br BackwardSquareState q0 q1) (b : BackwardCrossB q0 q1 q2)
  : eq
      (BackwardCrossSelection q0 q1 q2 (backward_cross_inverse q0 q1 q2 b))
      (backward_cross_selection_required q0 q1 q2 b)
      (backward_cross_selection_selected q0 q1 q2
         (backward_cross_inverse q0 q1 q2 b))
  ≔
  let a ≔ backward_cross_inverse q0 q1 q2 b in
  let D ≔ BackwardCrossSelection q0 q1 q2 a in
  let c ≔ backward_cross_selection_contr q0 q1 q2 a in
  let u ≔ backward_cross_selection_required q0 q1 q2 b in
  let v ≔ backward_cross_selection_selected q0 q1 q2 a in
  eq.cat D u (c .centre) v (c .contract u)
    (eq.inv D v (c .centre) (c .contract v))
