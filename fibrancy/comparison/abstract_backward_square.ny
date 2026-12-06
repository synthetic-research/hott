import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/boundary_axes"
import "../boundary/fresh_boundary"
import "../boundary/direct_fresh_axes"
import "../boundary/direct_fresh_parameters"
import "../boundary/boundary_decoration"
import "fresh_child_uniform"
import "fresh_local_uniform"
import "observation_families"
import "comparison_tower"
import "../foundations/bridge_equivalence"
import "../foundations/dependent_equality"
import "../boundary/compatible_sections"
import "forward_specs"
import "abstract_backward_family"
import "abstract_backward_grid"
import "../boundary/parameter_selection"
import "abstract_backward_bridge"

def abstract_backward_square_previous : Dim ≔ suc. zero.

def abstract_backward_square_dimension : Dim
  ≔ suc. abstract_backward_square_previous

def AbstractBackwardSquareBoundary : Type
  ≔ (boundary_n abstract_backward_square_dimension AbstractBackwardFamily)
      .base

def AbstractBackwardSquareFirst (q : AbstractBackwardSquareBoundary) : Type
  ≔ Br (r ↦ Br isFibrant (r .s2 .A) (r .z0 .fst) (r .z1 .fst)) (q .s2)
      (q .z0 .fst) (q .z1 .fst)

def AbstractBackwardSquareCode (q : AbstractBackwardSquareBoundary)
  (v : AbstractBackwardSquareFirst q)
  : Type
  ≔ rel AbstractBackwardBridgeCode (q .s2) v (q .z0 .snd) (q .z1 .snd)

def abstract_backward_square_swap (q : AbstractBackwardSquareBoundary)
  : AbstractBackwardSquareBoundary
  ≔ swap_boundary_base AbstractBackwardFamily q

def abstract_backward_square_seed
  (f : FillAt abstract_backward_square_previous AbstractBackwardFamily)
  (q : AbstractBackwardSquareBoundary)
  : Br
      ((boundary_n abstract_backward_square_previous AbstractBackwardFamily)
         .fibre) (q .s2) (f (q .s0)) (f (q .s1))
  ≔ rel f (q .s2)

def abstract_backward_square_cell (q0 q1 : AbstractBackwardSquareBoundary)
  (q2 : Br AbstractBackwardSquareBoundary q0 q1)
  : Cell AbstractBackwardSquareBoundary
  ≔ (lo ≔ q0, hi ≔ q1, mid ≔ q2)

def AbstractBackwardSquareRight : Type
  ≔ (x : Cell AbstractBackwardSquareBoundary)
    → (boundary_n abstract_backward_square_dimension
         CompatibleSectionFamily) .fibre
        (direct_fresh_boundary abstract_backward_square_dimension
           AbstractBackwardFamily CompatibleSectionFamily
           abstract_backward_right x)

def AbstractBackwardSquareLeft : Type
  ≔ (x : Cell AbstractBackwardSquareBoundary)
    → (boundary_n abstract_backward_square_dimension
         CompatibleSectionFamily) .fibre
        (direct_fresh_boundary abstract_backward_square_dimension
           AbstractBackwardFamily CompatibleSectionFamily
           abstract_backward_left x)

def abstract_backward_square_child_a
  (x : Cell AbstractBackwardSquareBoundary)
  (b : ParameterAt abstract_backward_square_dimension
         AbstractBackwardFamily (s ↦ s .A) (x .lo))
  (c : ParameterAt abstract_backward_square_dimension
         AbstractBackwardFamily (s ↦ s .A) (x .hi))
  : AbstractBackwardGridA abstract_backward_square_dimension x
  ≔ direct_pack_fresh_endpoints abstract_backward_square_dimension
      AbstractBackwardFamily (s ↦ s .A) x b c

def abstract_backward_square_child_b
  (x : Cell AbstractBackwardSquareBoundary)
  (b : ParameterAt abstract_backward_square_dimension
         AbstractBackwardFamily (s ↦ s .B) (x .lo))
  (c : ParameterAt abstract_backward_square_dimension
         AbstractBackwardFamily (s ↦ s .B) (x .hi))
  : AbstractBackwardGridB abstract_backward_square_dimension x
  ≔ direct_pack_fresh_endpoints abstract_backward_square_dimension
      AbstractBackwardFamily (s ↦ s .B) x b c

def abstract_backward_square_child
  (x : Cell AbstractBackwardSquareBoundary)
  (a : AbstractBackwardGridA abstract_backward_square_dimension x)
  : AbstractBackwardSquareBoundary
  ≔ abstract_backward_grid_child abstract_backward_square_dimension x a
      (abstract_backward_grid_selected abstract_backward_square_dimension x
         a)

def abstract_backward_square_first
  (f : FillAt abstract_backward_square_previous AbstractBackwardFamily)
  (q : AbstractBackwardSquareBoundary)
  (right : AbstractBackwardSquareRight) (left : AbstractBackwardSquareLeft)
  : AbstractBackwardSquareFirst q
  ≔ [
| .trr.1 ↦ b ⤇
    (sym
       (abstract_backward_square_seed f (abstract_backward_square_swap q)
          .fst)) .trr.1 b.2
| .trl.1 ↦ b ⤇
    (sym
       (abstract_backward_square_seed f (abstract_backward_square_swap q)
          .fst)) .trl.1 b.2
| .liftr.1 ↦ b ⤇
    (sym
       (abstract_backward_square_seed f (abstract_backward_square_swap q)
          .fst)) .liftr.1 b.2
| .liftl.1 ↦ b ⤇
    (sym
       (abstract_backward_square_seed f (abstract_backward_square_swap q)
          .fst)) .liftl.1 b.2
| .id.1 ↦ b c ⤇
    (sym
       (abstract_backward_square_seed f (abstract_backward_square_swap q)
          .fst)) .id.1 b.2 c.2
| .trr.2 ↦ b ⤇ (abstract_backward_square_seed f q .fst) .trr.2 b.2
| .trl.2 ↦ b ⤇ (abstract_backward_square_seed f q .fst) .trl.2 b.2
| .liftr.2 ↦ b ⤇ (abstract_backward_square_seed f q .fst) .liftr.2 b.2
| .liftl.2 ↦ b ⤇ (abstract_backward_square_seed f q .fst) .liftl.2 b.2
| .id.2 ↦ b c ⤇ (abstract_backward_square_seed f q .fst) .id.2 b.2 c.2
| .trr.p ⤇ b ⤇
    (right.0 (abstract_backward_square_cell q.0 q.1 q.2) .obs b.22) .fst
| .trl.p ⤇ b ⤇
    (left.0 (abstract_backward_square_cell q.0 q.1 q.2) .obs b.22) .fst
| .liftr.p ⤇ b ⤇
    (right.0 (abstract_backward_square_cell q.0 q.1 q.2) .obs b.22) .snd
| .liftl.p ⤇ b ⤇
    (left.0 (abstract_backward_square_cell q.0 q.1 q.2) .obs b.22) .snd
| .id.p ⤇ b c ⤇
    abstract_backward_square_first f.0
      (abstract_backward_square_child
         (abstract_backward_square_cell q.0 q.1 q.2)
         (abstract_backward_square_child_a
            (abstract_backward_square_cell q.0 q.1 q.2)
            ((b.00, (b.10, b.20)),
             ((b.01, (b.11, b.21)), (b.02, (b.12, b.22))))
            ((c.00, (c.10, c.20)),
             ((c.01, (c.11, c.21)), (c.02, (c.12, c.22)))))) right.0 left.0]

def abstract_backward_square_code_at
  (f : FillAt abstract_backward_square_previous AbstractBackwardFamily)
  (q : AbstractBackwardSquareBoundary)
  (right : AbstractBackwardSquareRight) (left : AbstractBackwardSquareLeft)
  (v : AbstractBackwardSquareFirst q)
  (h : eq (AbstractBackwardSquareFirst q)
         (abstract_backward_square_first f q right left) v)
  : AbstractBackwardSquareCode q v
  ≔ match h [
| rfl. ↦ [
  | .trr.1 ↦ a ⤇
      (sym
         (abstract_backward_square_seed f (abstract_backward_square_swap q)
            .snd)) .trr.1 a.2
  | .trl.1 ↦ a ⤇
      (sym
         (abstract_backward_square_seed f (abstract_backward_square_swap q)
            .snd)) .trl.1 a.2
  | .liftr.1 ↦ a ⤇
      (sym
         (abstract_backward_square_seed f (abstract_backward_square_swap q)
            .snd)) .liftr.1 a.2
  | .liftl.1 ↦ a ⤇
      (sym
         (abstract_backward_square_seed f (abstract_backward_square_swap q)
            .snd)) .liftl.1 a.2
  | .id.1 ↦ b c ⤇
      (sym
         (abstract_backward_square_seed f (abstract_backward_square_swap q)
            .snd)) .id.1 b.2 c.2
  | .trr.2 ↦ a ⤇ (abstract_backward_square_seed f q .snd) .trr.2 a.2
  | .trl.2 ↦ a ⤇ (abstract_backward_square_seed f q .snd) .trl.2 a.2
  | .liftr.2 ↦ a ⤇ (abstract_backward_square_seed f q .snd) .liftr.2 a.2
  | .liftl.2 ↦ a ⤇ (abstract_backward_square_seed f q .snd) .liftl.2 a.2
  | .id.2 ↦ b c ⤇ (abstract_backward_square_seed f q .snd) .id.2 b.2 c.2
  | .trr.p ⤇ a ⤇
      (right.0 (abstract_backward_square_cell q.0 q.1 q.2) .wit a.22) .fst
  | .trl.p ⤇ a ⤇
      (left.0 (abstract_backward_square_cell q.0 q.1 q.2) .wit a.22) .fst
  | .liftr.p ⤇ a ⤇
      (right.0 (abstract_backward_square_cell q.0 q.1 q.2) .wit a.22) .snd
  | .liftl.p ⤇ a ⤇
      (left.0 (abstract_backward_square_cell q.0 q.1 q.2) .wit a.22) .snd
  | .id.p ⤇ b c ⤇
      let x ≔ abstract_backward_square_cell q.0 q.1 q.2 in
      let k
        ≔ abstract_backward_square_child_b x
            ((b.00, (b.10, b.20)),
             ((b.01, (b.11, b.21)), (b.02, (b.12, b.22))))
            ((c.00, (c.10, c.20)),
             ((c.01, (c.11, c.21)), (c.02, (c.12, c.22)))) in
      let a
        ≔ abstract_backward_grid_inverse abstract_backward_square_dimension
            x k in
      let U
        ≔ AbstractBackwardGridPick abstract_backward_square_dimension x a
        in
      let u
        ≔ abstract_backward_grid_required
            abstract_backward_square_dimension x k in
      let w
        ≔ abstract_backward_grid_selected
            abstract_backward_square_dimension x a in
      let r
        ≔ abstract_backward_grid_child abstract_backward_square_dimension x
            a u in
      let H : U → AbstractBackwardSquareFirst r
        ≔ g ↦
          abstract_backward_square_first f.0
            (abstract_backward_grid_child
               abstract_backward_square_dimension x a g) right.0 left.0 in
      let p
        ≔ outer.ap U (AbstractBackwardSquareFirst r) H u w
            (abstract_backward_grid_path abstract_backward_square_dimension
               x k) in
      abstract_backward_square_code_at f.0 r right.0 left.0 (H w) p]]

def abstract_backward_square_code
  (f : FillAt abstract_backward_square_previous AbstractBackwardFamily)
  (q : AbstractBackwardSquareBoundary)
  (right : AbstractBackwardSquareRight) (left : AbstractBackwardSquareLeft)
  : AbstractBackwardSquareCode q
      (abstract_backward_square_first f q right left)
  ≔ abstract_backward_square_code_at f q right left
      (abstract_backward_square_first f q right left) rfl.

def abstract_backward_square_right : AbstractBackwardSquareRight
  ≔ direct_fresh_fill abstract_backward_square_dimension
      AbstractBackwardFamily CompatibleSectionFamily
      abstract_backward_right
      (compatible_section_fill_n abstract_backward_square_dimension)

def abstract_backward_square_left : AbstractBackwardSquareLeft
  ≔ direct_fresh_fill abstract_backward_square_dimension
      AbstractBackwardFamily CompatibleSectionFamily abstract_backward_left
      (compatible_section_fill_n abstract_backward_square_dimension)

def abstract_backward_square_fill
  (f : FillAt abstract_backward_square_previous AbstractBackwardFamily)
  : FillAt abstract_backward_square_dimension AbstractBackwardFamily
  ≔ q ↦ (
  abstract_backward_square_first f q abstract_backward_square_right
    abstract_backward_square_left,
  abstract_backward_square_code f q abstract_backward_square_right
    abstract_backward_square_left)
