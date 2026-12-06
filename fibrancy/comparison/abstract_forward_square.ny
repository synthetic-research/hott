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
import "abstract_forward_family"
import "abstract_forward_bridge"

def abstract_forward_square_previous : Dim ≔ suc. zero.

def abstract_forward_square_dimension : Dim
  ≔ suc. abstract_forward_square_previous

def AbstractForwardSquareBoundary : Type
  ≔ (boundary_n abstract_forward_square_dimension AbstractForwardFamily)
      .base

def AbstractForwardSquareFirst (q : AbstractForwardSquareBoundary) : Type
  ≔ Br (r ↦ Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst)) (q .s2)
      (q .z0 .fst) (q .z1 .fst)

def AbstractForwardSquareCode (q : AbstractForwardSquareBoundary)
  (v : AbstractForwardSquareFirst q)
  : Type
  ≔ rel AbstractForwardBridgeCode (q .s2) v (q .z0 .snd) (q .z1 .snd)

def abstract_forward_square_swap (q : AbstractForwardSquareBoundary)
  : AbstractForwardSquareBoundary
  ≔ swap_boundary_base AbstractForwardFamily q

def abstract_forward_square_seed
  (f : FillAt abstract_forward_square_previous AbstractForwardFamily)
  (q : AbstractForwardSquareBoundary)
  : Br
      ((boundary_n abstract_forward_square_previous AbstractForwardFamily)
         .fibre) (q .s2) (f (q .s0)) (f (q .s1))
  ≔ rel f (q .s2)

def abstract_forward_square_cell (q0 q1 : AbstractForwardSquareBoundary)
  (q2 : Br AbstractForwardSquareBoundary q0 q1)
  : Cell AbstractForwardSquareBoundary
  ≔ (lo ≔ q0, hi ≔ q1, mid ≔ q2)

def AbstractForwardSquareRight : Type
  ≔ (x : Cell AbstractForwardSquareBoundary)
    → (boundary_n abstract_forward_square_dimension CompatibleSectionFamily)
        .fibre
        (direct_fresh_boundary abstract_forward_square_dimension
           AbstractForwardFamily CompatibleSectionFamily
           abstract_forward_cell_right x)

def AbstractForwardSquareLeft : Type
  ≔ (x : Cell AbstractForwardSquareBoundary)
    → (boundary_n abstract_forward_square_dimension CompatibleSectionFamily)
        .fibre
        (direct_fresh_boundary abstract_forward_square_dimension
           AbstractForwardFamily CompatibleSectionFamily
           abstract_forward_cell_left x)

def abstract_forward_square_child (x : Cell AbstractForwardSquareBoundary)
  (b : ParameterAt abstract_forward_square_dimension AbstractForwardFamily
         (s ↦ s .B) (x .lo))
  (c : ParameterAt abstract_forward_square_dimension AbstractForwardFamily
         (s ↦ s .B) (x .hi))
  : AbstractForwardSquareBoundary
  ≔ direct_fresh_param_boundary abstract_forward_square_dimension
      AbstractForwardFamily AbstractForwardFamily AbstractForwardFreshInput
      abstract_forward_child_map x
      (direct_pack_fresh_endpoints abstract_forward_square_dimension
         AbstractForwardFamily (s ↦ s .B) x b c)

def abstract_forward_square_first
  (f : FillAt abstract_forward_square_previous AbstractForwardFamily)
  (q : AbstractForwardSquareBoundary) (right : AbstractForwardSquareRight)
  (left : AbstractForwardSquareLeft)
  : AbstractForwardSquareFirst q
  ≔ [
| .trr.1 ↦ b ⤇
    (sym
       (abstract_forward_square_seed f (abstract_forward_square_swap q)
          .fst)) .trr.1 b.2
| .trl.1 ↦ b ⤇
    (sym
       (abstract_forward_square_seed f (abstract_forward_square_swap q)
          .fst)) .trl.1 b.2
| .liftr.1 ↦ b ⤇
    (sym
       (abstract_forward_square_seed f (abstract_forward_square_swap q)
          .fst)) .liftr.1 b.2
| .liftl.1 ↦ b ⤇
    (sym
       (abstract_forward_square_seed f (abstract_forward_square_swap q)
          .fst)) .liftl.1 b.2
| .id.1 ↦ b c ⤇
    (sym
       (abstract_forward_square_seed f (abstract_forward_square_swap q)
          .fst)) .id.1 b.2 c.2
| .trr.2 ↦ b ⤇ (abstract_forward_square_seed f q .fst) .trr.2 b.2
| .trl.2 ↦ b ⤇ (abstract_forward_square_seed f q .fst) .trl.2 b.2
| .liftr.2 ↦ b ⤇ (abstract_forward_square_seed f q .fst) .liftr.2 b.2
| .liftl.2 ↦ b ⤇ (abstract_forward_square_seed f q .fst) .liftl.2 b.2
| .id.2 ↦ b c ⤇ (abstract_forward_square_seed f q .fst) .id.2 b.2 c.2
| .trr.p ⤇ b ⤇
    (right.0 (abstract_forward_square_cell q.0 q.1 q.2) .obs b.22) .fst
| .trl.p ⤇ b ⤇
    (left.0 (abstract_forward_square_cell q.0 q.1 q.2) .obs b.22) .fst
| .liftr.p ⤇ b ⤇
    (right.0 (abstract_forward_square_cell q.0 q.1 q.2) .obs b.22) .snd
| .liftl.p ⤇ b ⤇
    (left.0 (abstract_forward_square_cell q.0 q.1 q.2) .obs b.22) .snd
| .id.p ⤇ b c ⤇
    abstract_forward_square_first f.0
      (abstract_forward_square_child
         (abstract_forward_square_cell q.0 q.1 q.2)
         ((b.00, (b.10, b.20)),
          ((b.01, (b.11, b.21)), (b.02, (b.12, b.22))))
         ((c.00, (c.10, c.20)),
          ((c.01, (c.11, c.21)), (c.02, (c.12, c.22))))) right.0 left.0]

def abstract_forward_square_code
  (f : FillAt abstract_forward_square_previous AbstractForwardFamily)
  (q : AbstractForwardSquareBoundary) (right : AbstractForwardSquareRight)
  (left : AbstractForwardSquareLeft)
  : AbstractForwardSquareCode q
      (abstract_forward_square_first f q right left)
  ≔ [
| .trr.1 ↦ a ⤇
    (sym
       (abstract_forward_square_seed f (abstract_forward_square_swap q)
          .snd)) .trr.1 a.2
| .trl.1 ↦ a ⤇
    (sym
       (abstract_forward_square_seed f (abstract_forward_square_swap q)
          .snd)) .trl.1 a.2
| .liftr.1 ↦ a ⤇
    (sym
       (abstract_forward_square_seed f (abstract_forward_square_swap q)
          .snd)) .liftr.1 a.2
| .liftl.1 ↦ a ⤇
    (sym
       (abstract_forward_square_seed f (abstract_forward_square_swap q)
          .snd)) .liftl.1 a.2
| .id.1 ↦ b c ⤇
    (sym
       (abstract_forward_square_seed f (abstract_forward_square_swap q)
          .snd)) .id.1 b.2 c.2
| .trr.2 ↦ a ⤇ (abstract_forward_square_seed f q .snd) .trr.2 a.2
| .trl.2 ↦ a ⤇ (abstract_forward_square_seed f q .snd) .trl.2 a.2
| .liftr.2 ↦ a ⤇ (abstract_forward_square_seed f q .snd) .liftr.2 a.2
| .liftl.2 ↦ a ⤇ (abstract_forward_square_seed f q .snd) .liftl.2 a.2
| .id.2 ↦ b c ⤇ (abstract_forward_square_seed f q .snd) .id.2 b.2 c.2
| .trr.p ⤇ a ⤇
    (right.0 (abstract_forward_square_cell q.0 q.1 q.2) .wit a.22) .fst
| .trl.p ⤇ a ⤇
    (left.0 (abstract_forward_square_cell q.0 q.1 q.2) .wit a.22) .fst
| .liftr.p ⤇ a ⤇
    (right.0 (abstract_forward_square_cell q.0 q.1 q.2) .wit a.22) .snd
| .liftl.p ⤇ a ⤇
    (left.0 (abstract_forward_square_cell q.0 q.1 q.2) .wit a.22) .snd
| .id.p ⤇ b c ⤇
    abstract_forward_square_code f.0
      (abstract_forward_square_child
         (abstract_forward_square_cell q.0 q.1 q.2)
         ((b.00, (b.10, b.20)),
          ((b.01, (b.11, b.21)), (b.02, (b.12, b.22))))
         ((c.00, (c.10, c.20)),
          ((c.01, (c.11, c.21)), (c.02, (c.12, c.22))))) right.0 left.0]

def abstract_forward_square_right : AbstractForwardSquareRight
  ≔ direct_fresh_fill abstract_forward_square_dimension
      AbstractForwardFamily CompatibleSectionFamily
      abstract_forward_cell_right
      (compatible_section_fill_n abstract_forward_square_dimension)

def abstract_forward_square_left : AbstractForwardSquareLeft
  ≔ direct_fresh_fill abstract_forward_square_dimension
      AbstractForwardFamily CompatibleSectionFamily
      abstract_forward_cell_left
      (compatible_section_fill_n abstract_forward_square_dimension)

def abstract_forward_square_fill
  (f : FillAt abstract_forward_square_previous AbstractForwardFamily)
  : FillAt abstract_forward_square_dimension AbstractForwardFamily
  ≔ q ↦ (
  abstract_forward_square_first f q abstract_forward_square_right
    abstract_forward_square_left,
  abstract_forward_square_code f q abstract_forward_square_right
    abstract_forward_square_left)
