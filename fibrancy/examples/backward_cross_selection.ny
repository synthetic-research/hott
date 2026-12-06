import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/inverse"
import "../comparison/backward_specs"
import "../comparison/backward"
import "backward_direction_fill"
import "backward_cross_child"

{` Fixed-A selections at each cell. Unlike BackChoice, the A-input is
a parameter, not part of the freely varying selection. Checked in XVI. `}

def BackChoiceParam : Type ≔ sig (
  spec : BackSpecState,
  a : BackSpecAInput spec )

def BackChoiceFibre (p : BackChoiceParam) : Type
  ≔ Pair
      (Fibre (p .spec .s0 .B) (p .spec .s0 .A) (p .spec .s0 .e .fro)
         (p .a .fst))
      (x ↦
       Fibre (p .spec .s1 .B) (p .spec .s1 .A) (p .spec .s1 .e .fro)
         (p .a .snd))

def back_choice_fibre_contr (p : BackChoiceParam)
  : Contr (BackChoiceFibre p)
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

def back_choice_from_fibre (p : BackChoiceParam) (u : BackChoiceFibre p)
  : BackChoice (p .spec)
  ≔ (
  a ≔ p .a,
  b ≔ (u .fst .fst, u .snd .fst),
  p0 ≔ u .fst .snd,
  p1 ≔ u .snd .snd)

def back_choice_fibre_selected (p : BackChoiceParam) : BackChoiceFibre p
  ≔ (
  (p .spec .s0 .e .to (p .a .fst), p .spec .s0 .e .fro_to (p .a .fst)),
  (p .spec .s1 .e .to (p .a .snd), p .spec .s1 .e .fro_to (p .a .snd)))

def back_choice_fibre_selected_law (p : BackChoiceParam)
  : eq (BackChoice (p .spec))
      (back_choice_from_fibre p (back_choice_fibre_selected p))
      (back_choice_selected (p .spec) (p .a))
  ≔ rfl.

def BackChoiceRowParam : Type ≔ sig (
  p0 : BackChoiceParam,
  p1 : BackChoiceParam,
  p2 : Br BackChoiceParam p0 p1 )

def BackChoiceRow (r : BackChoiceRowParam) : Type
  ≔ Pair (BackChoiceFibre (r .p0))
      (u ↦
       Pair (BackChoiceFibre (r .p1)) (v ↦ Br BackChoiceFibre (r .p2) u v))

def back_choice_row_contr (r : BackChoiceRowParam)
  : Contr (BackChoiceRow r)
  ≔
  let U ≔ BackChoiceFibre (r .p0) in
  let V ≔ BackChoiceFibre (r .p1) in
  let R ≔ rel BackChoiceFibre (r .p2) in
  let c0 ≔ back_choice_fibre_contr (r .p0) in
  let c1 ≔ back_choice_fibre_contr (r .p1) in
  let c2 ≔ rel back_choice_fibre_contr (r .p2) in
  sigma_contr U (u ↦ Pair V (v ↦ R u v)) c0
    (u ↦ sigma_contr V (v ↦ R u v) c1 (v ↦ contr_bridge U V R c0 c1 c2 u v))

def back_choice_row_selected (r : BackChoiceRowParam) : BackChoiceRow r ≔ (
  back_choice_fibre_selected (r .p0),
  (back_choice_fibre_selected (r .p1),
   rel back_choice_fibre_selected (r .p2)))

def BackChoiceGrid (r0 r1 : BackChoiceRowParam)
  (r2 : Br BackChoiceRowParam r0 r1)
  : Type
  ≔ Pair (BackChoiceRow r0)
      (u ↦ Pair (BackChoiceRow r1) (v ↦ Br BackChoiceRow r2 u v))

def back_choice_grid_contr (r0 r1 : BackChoiceRowParam)
  (r2 : Br BackChoiceRowParam r0 r1)
  : Contr (BackChoiceGrid r0 r1 r2)
  ≔
  let U ≔ BackChoiceRow r0 in
  let V ≔ BackChoiceRow r1 in
  let R ≔ rel BackChoiceRow r2 in
  let c0 ≔ back_choice_row_contr r0 in
  let c1 ≔ back_choice_row_contr r1 in
  let c2 ≔ rel back_choice_row_contr r2 in
  sigma_contr U (u ↦ Pair V (v ↦ R u v)) c0
    (u ↦ sigma_contr V (v ↦ R u v) c1 (v ↦ contr_bridge U V R c0 c1 c2 u v))

def back_choice_grid_selected (r0 r1 : BackChoiceRowParam)
  (r2 : Br BackChoiceRowParam r0 r1)
  : BackChoiceGrid r0 r1 r2
  ≔ (
  back_choice_row_selected r0,
  (back_choice_row_selected r1, rel back_choice_row_selected r2))

def back_choice_grid_path (r0 r1 : BackChoiceRowParam)
  (r2 : Br BackChoiceRowParam r0 r1) (u v : BackChoiceGrid r0 r1 r2)
  : eq (BackChoiceGrid r0 r1 r2) u v
  ≔
  let D ≔ BackChoiceGrid r0 r1 r2 in
  let c ≔ back_choice_grid_contr r0 r1 r2 in
  eq.cat D u (c .centre) v (c .contract u)
    (eq.inv D v (c .centre) (c .contract v))

def BackCrossA (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : Type
  ≔ sig (
  a00 : BackSpecAInput
          (back_forget_boundary ((back_cross_y0 q0 q1 q2) .r0)),
  a01 : BackSpecAInput
          (back_forget_boundary ((back_cross_y0 q0 q1 q2) .r1)),
  a10 : BackSpecAInput
          (back_forget_boundary ((back_cross_y1 q0 q1 q2) .r0)),
  a11 : BackSpecAInput
          (back_forget_boundary ((back_cross_y1 q0 q1 q2) .r1)),
  a02 : Br BackSpecAInput
          (rel back_forget_boundary ((back_cross_y0 q0 q1 q2) .r2)) a00 a01,
  a12 : Br BackSpecAInput
          (rel back_forget_boundary ((back_cross_y1 q0 q1 q2) .r2)) a10 a11,
  a20 : Br BackSpecAInput
          (rel back_forget_boundary ((back_cross_x0 q0 q1 q2) .r2)) a00 a10,
  a21 : Br BackSpecAInput
          (rel back_forget_boundary ((back_cross_x1 q0 q1 q2) .r2)) a01 a11,
  a22 : BackSpecAInput⁽ᵖᵖ⁾ (back_cross_params q0 q1 q2) a02 a12 a20 a21 )

def BackCrossB (q0 q1 : BackSquareState) (q2 : Br BackSquareState q0 q1)
  : Type
  ≔ sig (
  b00 : BackSpecBInput
          (back_forget_boundary ((back_cross_y0 q0 q1 q2) .r0)),
  b01 : BackSpecBInput
          (back_forget_boundary ((back_cross_y0 q0 q1 q2) .r1)),
  b10 : BackSpecBInput
          (back_forget_boundary ((back_cross_y1 q0 q1 q2) .r0)),
  b11 : BackSpecBInput
          (back_forget_boundary ((back_cross_y1 q0 q1 q2) .r1)),
  b02 : Br BackSpecBInput
          (rel back_forget_boundary ((back_cross_y0 q0 q1 q2) .r2)) b00 b01,
  b12 : Br BackSpecBInput
          (rel back_forget_boundary ((back_cross_y1 q0 q1 q2) .r2)) b10 b11,
  b20 : Br BackSpecBInput
          (rel back_forget_boundary ((back_cross_x0 q0 q1 q2) .r2)) b00 b10,
  b21 : Br BackSpecBInput
          (rel back_forget_boundary ((back_cross_x1 q0 q1 q2) .r2)) b01 b11,
  b22 : BackSpecBInput⁽ᵖᵖ⁾ (back_cross_params q0 q1 q2) b02 b12 b20 b21 )

def back_cross_inverse (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1) (b : BackCrossB q0 q1 q2)
  : BackCrossA q0 q1 q2
  ≔ (
  a00 ≔
    back_choice_inverse
      (back_forget_boundary ((back_cross_y0 q0 q1 q2) .r0)) (b .b00),
  a01 ≔
    back_choice_inverse
      (back_forget_boundary ((back_cross_y0 q0 q1 q2) .r1)) (b .b01),
  a10 ≔
    back_choice_inverse
      (back_forget_boundary ((back_cross_y1 q0 q1 q2) .r0)) (b .b10),
  a11 ≔
    back_choice_inverse
      (back_forget_boundary ((back_cross_y1 q0 q1 q2) .r1)) (b .b11),
  a02 ≔
    rel back_choice_inverse
      (rel back_forget_boundary ((back_cross_y0 q0 q1 q2) .r2)) (b .b02),
  a12 ≔
    rel back_choice_inverse
      (rel back_forget_boundary ((back_cross_y1 q0 q1 q2) .r2)) (b .b12),
  a20 ≔
    rel back_choice_inverse
      (rel back_forget_boundary ((back_cross_x0 q0 q1 q2) .r2)) (b .b20),
  a21 ≔
    rel back_choice_inverse
      (rel back_forget_boundary ((back_cross_x1 q0 q1 q2) .r2)) (b .b21),
  a22 ≔ back_choice_inverse⁽ᵖᵖ⁾ (back_cross_params q0 q1 q2) (b .b22))

def back_cross_row0 (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1) (a : BackCrossA q0 q1 q2)
  : BackChoiceRowParam
  ≔ (
  p0 ≔ (
    spec ≔ back_forget_boundary ((back_cross_y0 q0 q1 q2) .r0),
    a ≔ a .a00),
  p1 ≔ (
    spec ≔ back_forget_boundary ((back_cross_y0 q0 q1 q2) .r1),
    a ≔ a .a01),
  p2 ≔ (
    spec ≔ rel back_forget_boundary ((back_cross_y0 q0 q1 q2) .r2),
    a ≔ a .a02))

def back_cross_row1 (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1) (a : BackCrossA q0 q1 q2)
  : BackChoiceRowParam
  ≔ (
  p0 ≔ (
    spec ≔ back_forget_boundary ((back_cross_y1 q0 q1 q2) .r0),
    a ≔ a .a10),
  p1 ≔ (
    spec ≔ back_forget_boundary ((back_cross_y1 q0 q1 q2) .r1),
    a ≔ a .a11),
  p2 ≔ (
    spec ≔ rel back_forget_boundary ((back_cross_y1 q0 q1 q2) .r2),
    a ≔ a .a12))

def back_cross_row2 (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1) (a : BackCrossA q0 q1 q2)
  : Br BackChoiceRowParam (back_cross_row0 q0 q1 q2 a)
      (back_cross_row1 q0 q1 q2 a)
  ≔ (
  p0 ≔ (
    spec ≔ rel back_forget_boundary ((back_cross_x0 q0 q1 q2) .r2),
    a ≔ a .a20),
  p1 ≔ (
    spec ≔ rel back_forget_boundary ((back_cross_x1 q0 q1 q2) .r2),
    a ≔ a .a21),
  p2 ≔ (spec ≔ sym (back_cross_params q0 q1 q2), a ≔ sym (a .a22)))

def BackCrossSelection (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1) (a : BackCrossA q0 q1 q2)
  : Type
  ≔ BackChoiceGrid (back_cross_row0 q0 q1 q2 a)
      (back_cross_row1 q0 q1 q2 a) (back_cross_row2 q0 q1 q2 a)

def back_cross_selection_contr (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1) (a : BackCrossA q0 q1 q2)
  : Contr (BackCrossSelection q0 q1 q2 a)
  ≔ back_choice_grid_contr (back_cross_row0 q0 q1 q2 a)
      (back_cross_row1 q0 q1 q2 a) (back_cross_row2 q0 q1 q2 a)

def back_cross_selection_selected (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1) (a : BackCrossA q0 q1 q2)
  : BackCrossSelection q0 q1 q2 a
  ≔ back_choice_grid_selected (back_cross_row0 q0 q1 q2 a)
      (back_cross_row1 q0 q1 q2 a) (back_cross_row2 q0 q1 q2 a)

def back_cross_selection_child (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1) (a : BackCrossA q0 q1 q2)
  (g : BackCrossSelection q0 q1 q2 a)
  : BackSquareState
  ≔
  let r0 ≔ back_cross_row0 q0 q1 q2 a in
  let r1 ≔ back_cross_row1 q0 q1 q2 a in
  let r2 ≔ back_cross_row2 q0 q1 q2 a in
  back_cross_child_at q0 q1 q2
    (back_choice_from_fibre (r0 .p0) (g .fst .fst))
    (back_choice_from_fibre (r0 .p1) (g .fst .snd .fst))
    (back_choice_from_fibre (r1 .p0) (g .snd .fst .fst))
    (back_choice_from_fibre (r1 .p1) (g .snd .fst .snd .fst))
    (rel back_choice_from_fibre (r0 .p2) (g .fst .snd .snd))
    (rel back_choice_from_fibre (r1 .p2) (g .snd .fst .snd .snd))
    (rel back_choice_from_fibre (r2 .p0) (g .snd .snd .fst))
    (rel back_choice_from_fibre (r2 .p1) (g .snd .snd .snd .fst))
    (sym (back_choice_from_fibre⁽ᵖᵖ⁾ (r2 .p2) (g .snd .snd .snd .snd)))

{` Required selections use reflexivity, with exactly the prescribed B
data. Taking the higher action of this point map keeps the whole
required square coherent. `}
def back_choice_fibre_required (p : BackSpecState) (b : BackSpecBInput p)
  : BackChoiceFibre (spec ≔ p, a ≔ back_choice_inverse p b)
  ≔ ((b .fst, rfl.), (b .snd, rfl.))

def back_cross_selection_required (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1) (b : BackCrossB q0 q1 q2)
  : BackCrossSelection q0 q1 q2 (back_cross_inverse q0 q1 q2 b)
  ≔ (
  ((back_choice_fibre_required
      (back_forget_boundary ((back_cross_y0 q0 q1 q2) .r0)) (b .b00)),
   ((back_choice_fibre_required
       (back_forget_boundary ((back_cross_y0 q0 q1 q2) .r1)) (b .b01)),
    (rel back_choice_fibre_required
       (rel back_forget_boundary ((back_cross_y0 q0 q1 q2) .r2)) (b .b02)))),
  (((back_choice_fibre_required
       (back_forget_boundary ((back_cross_y1 q0 q1 q2) .r0)) (b .b10)),
    ((back_choice_fibre_required
        (back_forget_boundary ((back_cross_y1 q0 q1 q2) .r1)) (b .b11)),
     (rel back_choice_fibre_required
        (rel back_forget_boundary ((back_cross_y1 q0 q1 q2) .r2)) (b .b12)))),
   ((rel back_choice_fibre_required
       (rel back_forget_boundary ((back_cross_x0 q0 q1 q2) .r2)) (b .b20)),
    ((rel back_choice_fibre_required
        (rel back_forget_boundary ((back_cross_x1 q0 q1 q2) .r2)) (b .b21)),
     (sym
        (back_choice_fibre_required⁽ᵖᵖ⁾ (back_cross_params q0 q1 q2)
           (b .b22)))))))

def back_cross_selection_path (q0 q1 : BackSquareState)
  (q2 : Br BackSquareState q0 q1) (b : BackCrossB q0 q1 q2)
  : eq (BackCrossSelection q0 q1 q2 (back_cross_inverse q0 q1 q2 b))
      (back_cross_selection_required q0 q1 q2 b)
      (back_cross_selection_selected q0 q1 q2
         (back_cross_inverse q0 q1 q2 b))
  ≔
  let a ≔ back_cross_inverse q0 q1 q2 b in
  let D ≔ BackCrossSelection q0 q1 q2 a in
  let c ≔ back_cross_selection_contr q0 q1 q2 a in
  let u ≔ back_cross_selection_required q0 q1 q2 b in
  let v ≔ back_cross_selection_selected q0 q1 q2 a in
  eq.cat D u (c .centre) v (c .contract u)
    (eq.inv D v (c .centre) (c .contract v))
