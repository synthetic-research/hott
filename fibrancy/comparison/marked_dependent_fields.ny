import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/dependent_equality"
import "../foundations/fibrancy_transfer"
import "../foundations/bridge_equivalence"
import "backward_specs"
import "../boundary/compatible_sections"
import "forward"
import "backward"

{` At a degenerate marked extension, the tuple contains the
actual transport, its dependent lift and both comparison codes.
The higher action of that evaluator must select the fresh axis
of the higher native witness. The input bridge is arbitrary. `}
def marked_forward_boundary (s : ForwardState) (w : ForwardFibre s)
  : ForwardBoundary
  ≔ (s0 ≔ s, s1 ≔ s, s2 ≔ rel s, z0 ≔ w, z1 ≔ w)

def marked_forward_right_spec (s : ForwardState) : SectionSpec
  ≔ bridge_right_spec s s (rel s)

def marked_forward_right_tuple (s : ForwardState) (w : ForwardFibre s)
  (a : s .A)
  : Tuple (marked_forward_right_spec s) a
  ≔ compatible_section_tuple (marked_forward_right_spec s)
      (forward_observations (marked_forward_boundary s w) (rel w) .right) a

def marked_forward_right_action (s0 s1 : ForwardState)
  (q : Br ForwardState s0 s1) (w0 : ForwardFibre s0) (w1 : ForwardFibre s1)
  (w : Br ForwardFibre q w0 w1) (a0 : s0 .A) (a1 : s1 .A) (a2 : q .A a0 a1)
  : eq
      (rel Tuple (rel marked_forward_right_spec q) a2
         (marked_forward_right_tuple s0 w0 a0)
         (marked_forward_right_tuple s1 w1 a1))
      (rel marked_forward_right_tuple q w a2)
      (((rel w) .fst .trr.2 (q .e .to a2),
        (rel w) .fst .liftr.2 (q .e .to a2)),
       ((rel w) .snd .trr.2 a2, (rel w) .snd .liftr.2 a2))
  ≔ rfl.

def marked_forward_left_spec (s : ForwardState) : SectionSpec
  ≔ bridge_left_spec s s (rel s)

def marked_forward_left_tuple (s : ForwardState) (w : ForwardFibre s)
  (a : s .A)
  : Tuple (marked_forward_left_spec s) a
  ≔ compatible_section_tuple (marked_forward_left_spec s)
      (forward_observations (marked_forward_boundary s w) (rel w) .left) a

def marked_forward_left_action (s0 s1 : ForwardState)
  (q : Br ForwardState s0 s1) (w0 : ForwardFibre s0) (w1 : ForwardFibre s1)
  (w : Br ForwardFibre q w0 w1) (a0 : s0 .A) (a1 : s1 .A) (a2 : q .A a0 a1)
  : eq
      (rel Tuple (rel marked_forward_left_spec q) a2
         (marked_forward_left_tuple s0 w0 a0)
         (marked_forward_left_tuple s1 w1 a1))
      (rel marked_forward_left_tuple q w a2)
      (((rel w) .fst .trl.2 (q .e .to a2),
        (rel w) .fst .liftl.2 (q .e .to a2)),
       ((rel w) .snd .trl.2 a2, (rel w) .snd .liftl.2 a2))
  ≔ rfl.

def marked_forward_child_state (s : ForwardState) (b c : s .B)
  : ForwardState
  ≔ forward_child_state s s (rel s) b c

def marked_forward_child_value (s : ForwardState) (w : ForwardFibre s)
  (b c : s .B)
  : ForwardFibre (marked_forward_child_state s b c)
  ≔ ((rel w) .fst .id b c, (rel w) .snd .id b c)

def marked_forward_child_action (s0 s1 : ForwardState)
  (q : Br ForwardState s0 s1) (w0 : ForwardFibre s0) (w1 : ForwardFibre s1)
  (w : Br ForwardFibre q w0 w1) (b0 : s0 .B) (b1 : s1 .B) (b2 : q .B b0 b1)
  (c0 : s0 .B) (c1 : s1 .B) (c2 : q .B c0 c1)
  : eq
      (rel ForwardFibre (rel marked_forward_child_state q b2 c2)
         (marked_forward_child_value s0 w0 b0 c0)
         (marked_forward_child_value s1 w1 b1 c1))
      (rel marked_forward_child_value q w b2 c2)
      ((rel w) .fst .id.2 b2 c2, (rel w) .snd .id.2 b2 c2)
  ≔ rfl.

def marked_backward_boundary (s : BackwardState) (w : BackwardFibre s)
  : BackwardBoundary
  ≔ (s0 ≔ s, s1 ≔ s, s2 ≔ rel s, z0 ≔ w, z1 ≔ w)

def marked_backward_right_spec (s : BackwardState) : SectionSpec
  ≔ backward_right_spec (s .A) (s .A) (s .B) (s .B) (rel (s .A))
      (rel (s .B)) (s .e) (s .e) (rel (s .e)) (s .Bf) (s .Bf) (rel (s .Bf))

def marked_backward_right_tuple (s : BackwardState) (w : BackwardFibre s)
  (a : s .A)
  : Tuple (marked_backward_right_spec s) a
  ≔ compatible_section_tuple (marked_backward_right_spec s)
      (backward_observations (marked_backward_boundary s w) (rel w) .right)
      a

def marked_backward_right_action (s0 s1 : BackwardState)
  (q : Br BackwardState s0 s1) (w0 : BackwardFibre s0)
  (w1 : BackwardFibre s1) (w : Br BackwardFibre q w0 w1) (a0 : s0 .A)
  (a1 : s1 .A) (a2 : q .A a0 a1)
  : eq
      (rel Tuple (rel marked_backward_right_spec q) a2
         (marked_backward_right_tuple s0 w0 a0)
         (marked_backward_right_tuple s1 w1 a1))
      (rel marked_backward_right_tuple q w a2)
      (((rel w) .fst .trr.2 a2, (rel w) .fst .liftr.2 a2),
       ((rel w) .snd .trr.2 a2, (rel w) .snd .liftr.2 a2))
  ≔ rfl.

def marked_backward_left_spec (s : BackwardState) : SectionSpec
  ≔ backward_left_spec (s .A) (s .A) (s .B) (s .B) (rel (s .A))
      (rel (s .B)) (s .e) (s .e) (rel (s .e)) (s .Bf) (s .Bf) (rel (s .Bf))

def marked_backward_left_tuple (s : BackwardState) (w : BackwardFibre s)
  (a : s .A)
  : Tuple (marked_backward_left_spec s) a
  ≔ compatible_section_tuple (marked_backward_left_spec s)
      (backward_observations (marked_backward_boundary s w) (rel w) .left)
      a

def marked_backward_left_action (s0 s1 : BackwardState)
  (q : Br BackwardState s0 s1) (w0 : BackwardFibre s0)
  (w1 : BackwardFibre s1) (w : Br BackwardFibre q w0 w1) (a0 : s0 .A)
  (a1 : s1 .A) (a2 : q .A a0 a1)
  : eq
      (rel Tuple (rel marked_backward_left_spec q) a2
         (marked_backward_left_tuple s0 w0 a0)
         (marked_backward_left_tuple s1 w1 a1))
      (rel marked_backward_left_tuple q w a2)
      (((rel w) .fst .trl.2 a2, (rel w) .fst .liftl.2 a2),
       ((rel w) .snd .trl.2 a2, (rel w) .snd .liftl.2 a2))
  ≔ rfl.

def marked_backward_child_state (s : BackwardState) (b c : s .B)
  : BackwardState
  ≔ (
  A ≔ rel (s .A) (s .e .fro b) (s .e .fro c),
  B ≔ rel (s .B) b c,
  e ≔
    bridge_equiv (s .A) (s .A) (rel (s .A)) (s .B) (s .B) (rel (s .B))
      (s .e) (s .e) (rel (s .e)) b c,
  Bf ≔ (rel (s .Bf)) .id b c)

def marked_backward_child_value (s : BackwardState) (w : BackwardFibre s)
  (b c : s .B)
  : BackwardFibre (marked_backward_child_state s b c)
  ≔ ((rel w) .fst .id (s .e .fro b) (s .e .fro c), (rel w) .snd .id b c)

def marked_backward_child_action (s0 s1 : BackwardState)
  (q : Br BackwardState s0 s1) (w0 : BackwardFibre s0)
  (w1 : BackwardFibre s1) (w : Br BackwardFibre q w0 w1) (b0 : s0 .B)
  (b1 : s1 .B) (b2 : q .B b0 b1) (c0 : s0 .B) (c1 : s1 .B)
  (c2 : q .B c0 c1)
  : eq
      (rel BackwardFibre (rel marked_backward_child_state q b2 c2)
         (marked_backward_child_value s0 w0 b0 c0)
         (marked_backward_child_value s1 w1 b1 c1))
      (rel marked_backward_child_value q w b2 c2)
      ((rel w) .fst .id.2 (q .e .fro b2) (q .e .fro c2),
       (rel w) .snd .id.2 b2 c2)
  ≔ rfl.

