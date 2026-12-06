import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "comparison_tower"
import "forward"
import "backward"
import "../examples/backward_direction_fill"
import "../examples/backward_cross_child"

{` Both maps retain the actual side witnesses. The backward parameter
includes the two inverse-image paths, not just their endpoints. `}
def ForwardFreshInput (x : Cell ForwardState) : Type
  ≔ Pair (x .lo .B) (b ↦ x .hi .B)

def forward_child_map
  : FamMap
      (DecoratedFamily (CompleteFamily ForwardFamily) ForwardFreshInput)
      ForwardFamily
  ≔ (
  base ≔ s ↦
    forward_child_state (s .fst .lo) (s .fst .hi) (s .fst .mid)
      (s .snd .fst) (s .snd .snd),
  fibre ≔ s z ↦
    forward_child_at (s .fst .lo) (s .fst .hi) (s .fst .mid) (z .fst)
      (z .snd .fst) (z .snd .snd) (s .snd .fst) (s .snd .snd))

def backward_cell_spec (x : Cell BackwardState) : BackwardSpecState ≔ (
  s0 ≔ x .lo,
  s1 ≔ x .hi,
  s2 ≔ x .mid)

def BackwardFreshInput (x : Cell BackwardState) : Type
  ≔ BackwardChoice (backward_cell_spec x)

def backward_child_map
  : FamMap
      (DecoratedFamily (CompleteFamily BackwardFamily) BackwardFreshInput)
      BackwardFamily
  ≔ (
  base ≔ s ↦ backward_choice_child (backward_cell_spec (s .fst)) (s .snd),
  fibre ≔ s z ↦
    backward_choice_value
      (s0 ≔ s .fst .lo,
       s1 ≔ s .fst .hi,
       s2 ≔ s .fst .mid,
       z0 ≔ z .fst,
       z1 ≔ z .snd .fst) (z .snd .snd) (s .snd))

def forward_fresh_child (n : Dim)
  (x : Cell ((boundary_n n ForwardFamily) .base))
  (p : FreshParam n ForwardFamily ForwardFreshInput x)
  : (boundary_n n ForwardFamily) .base
  ≔ fresh_param_boundary n ForwardFamily ForwardFamily ForwardFreshInput
      forward_child_map x p

def backward_fresh_child (n : Dim)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  (p : FreshParam n BackwardFamily BackwardFreshInput x)
  : (boundary_n n BackwardFamily) .base
  ≔ fresh_param_boundary n BackwardFamily BackwardFamily BackwardFreshInput
      backward_child_map x p

{` Conditional same-depth fresh recursive results. This is a boundary
transition, not a structural recursion on dimension or a full filler. `}
def forward_fresh_child_value (n : Dim) (f : FillAt n ForwardFamily)
  (x : Cell ((boundary_n n ForwardFamily) .base))
  (p : FreshParam n ForwardFamily ForwardFreshInput x)
  : (boundary_n n ForwardFamily) .fibre (forward_fresh_child n x p)
  ≔ f (forward_fresh_child n x p)

def backward_fresh_child_value (n : Dim) (f : FillAt n BackwardFamily)
  (x : Cell ((boundary_n n BackwardFamily) .base))
  (p : FreshParam n BackwardFamily BackwardFreshInput x)
  : (boundary_n n BackwardFamily) .fibre (backward_fresh_child n x p)
  ≔ f (backward_fresh_child n x p)
