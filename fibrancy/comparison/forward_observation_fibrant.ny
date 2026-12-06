import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../foundations/inner_contraction"
import "../boundary/hereditary_inhabitance"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/product_boundary"
import "../boundary/section_lifts"
import "../boundary/section_coherence"
import "../boundary/fibrant_sigma"
import "../boundary/fibrant_pi"
import "../boundary/fibrant_slices"
import "forward"
import "comparison_tower"
import "observation_families"
import "forward_observation_lifts"
import "observation_input_fibrancy"
import "tower_lifts"

{` The target section is chosen from the same-depth lifts. These
squares are full relative choice data, not a claimed section bridge. `}
def forward_child_right_square (n : Dim)
  (l : LiftOps ((boundary_n n ForwardFamily) .base)
         ((boundary_n n ForwardFamily) .fibre))
  (s0 s1 : (boundary_n n ForwardStepFamily) .base)
  (s2 : Br ((boundary_n n ForwardStepFamily) .base) s0 s1)
  (f : (boundary_n n ForwardStepFamily) .fibre s0)
  (b : forward_step_input n s1)
  (u : SourceInput (forward_step_input n s0) (forward_step_input n s1)
         (rel (forward_step_input n) s2) b)
  : let r ≔ forward_step_lift_rep n in
    let G ≔ boundary_n n ForwardFamily in
    let q0 ≔ (r .base s0) .snd .snd in
    let q1 ≔ (r .base s1) .snd .snd in
    let q2 ≔ (rel (r .base) s2) .snd .snd in
    let g ≔ (r .fibre s0 .fro f) .snd .snd in
    let t ≔ forward_source_slice_total n s0 s1 s2 b in
    Pair (Br (SourceInput (q0 .I) (q1 .I) (q2 .I) b) u (t .centre))
      (p ↦
       rel (RightChoice G q0 q1 q2 g b) p (right_choice G l q0 q1 q2 g b u)
         (right_choice G l q0 q1 q2 g b (t .centre)))
  ≔
  let r ≔ forward_step_lift_rep n in
  right_choice_square (boundary_n n ForwardFamily) l
    ((r .base s0) .snd .snd) ((r .base s1) .snd .snd)
    ((rel (r .base) s2) .snd .snd) ((r .fibre s0 .fro f) .snd .snd) b
    (forward_source_slice_total n s0 s1 s2 b) u

def forward_child_left_square (n : Dim)
  (l : LiftOps ((boundary_n n ForwardFamily) .base)
         ((boundary_n n ForwardFamily) .fibre))
  (s0 s1 : (boundary_n n ForwardStepFamily) .base)
  (s2 : Br ((boundary_n n ForwardStepFamily) .base) s0 s1)
  (g : (boundary_n n ForwardStepFamily) .fibre s1)
  (a : forward_step_input n s0)
  (u : TargetInput (forward_step_input n s0) (forward_step_input n s1)
         (rel (forward_step_input n) s2) a)
  : let r ≔ forward_step_lift_rep n in
    let G ≔ boundary_n n ForwardFamily in
    let q0 ≔ (r .base s0) .snd .snd in
    let q1 ≔ (r .base s1) .snd .snd in
    let q2 ≔ (rel (r .base) s2) .snd .snd in
    let f ≔ (r .fibre s1 .fro g) .snd .snd in
    let t ≔ forward_target_slice_total n s0 s1 s2 a in
    Pair (Br (TargetInput (q0 .I) (q1 .I) (q2 .I) a) u (t .centre))
      (p ↦
       rel (LeftChoice G q0 q1 q2 f a) p (left_choice G l q0 q1 q2 f a u)
         (left_choice G l q0 q1 q2 f a (t .centre)))
  ≔
  let r ≔ forward_step_lift_rep n in
  left_choice_square (boundary_n n ForwardFamily) l
    ((r .base s0) .snd .snd) ((r .base s1) .snd .snd)
    ((rel (r .base) s2) .snd .snd) ((r .fibre s1 .fro g) .snd .snd) a
    (forward_target_slice_total n s0 s1 s2 a) u

{` Full Step lifts, now with no outer-contractible slice hypothesis.
This uses the stronger POINTWISE fibrancy assumption (and its higher
action), not just ordinary LiftOps at the given depth. `}
def forward_step_fibrant_n (n : Dim)
  (c : (s : (boundary_n n ForwardFamily) .base)
       → isFibrant ((boundary_n n ForwardFamily) .fibre s))
  (s : (boundary_n n ForwardStepFamily) .base)
  : isFibrant ((boundary_n n ForwardStepFamily) .fibre s)
  ≔
  let A ≔ boundary_n n ActualFamily in
  let G ≔ boundary_n n ForwardFamily in
  let m ≔ forward_step_lift_rep n in
  let t ≔ m .base s in
  let X ≔ A .fibre (t .fst) in
  let Y ≔ A .fibre (t .snd .fst) in
  let Z ≔ SectionValue G (t .snd .snd) in
  let af
    ≔ total_fibrant X
        (boundary_total_n n ActualFamily total_actual (t .fst)) in
  let bf
    ≔ total_fibrant Y
        (boundary_total_n n ActualFamily total_actual (t .snd .fst)) in
  let cf
    ≔ fibrant_pi (t .snd .snd .I) (i ↦ G .fibre (t .snd .snd .state i))
        (forward_step_input_fibrant n s) (i ↦ c (t .snd .snd .state i)) in
  transfer ((ForwardStepPackageAt n) .fibre t)
    ((boundary_n n ForwardStepFamily) .fibre s) (m .fibre s)
    (fibrant_pair X (Pair Y (y ↦ Z)) af (fibrant_pair Y Z bf cf))

def forward_step_fibrant_lifts (n : Dim)
  (c : (s : (boundary_n n ForwardFamily) .base)
       → isFibrant ((boundary_n n ForwardFamily) .fibre s))
  : LiftOps ((boundary_n n ForwardStepFamily) .base)
      ((boundary_n n ForwardStepFamily) .fibre)
  ≔ (
  right ≔ s0 s1 s2 a ↦
    let f ≔ rel (forward_step_fibrant_n n c) s2 in
    (f .trr a, f .liftr a),
  left ≔ s0 s1 s2 b ↦
    let f ≔ rel (forward_step_fibrant_n n c) s2 in
    (f .trl b, f .liftl b))
