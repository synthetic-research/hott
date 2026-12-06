import "../foundations/dependent_equality"
import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/backward_transfer"
import "../comparison/backward_specs"
import "../boundary/compatible_sections"
import "../comparison/backward"
import "backward_direction_fill"
import "../comparison/selections"

{` Candidate direct construction of the backward child-section bridge.
It uses contractible choices of inverse-image boundary data, not
BackwardObservationEta or Hereditary of the entire backward fibre. Checked with pinned Narya in checkpoint XVI. `}

def backward_child_at (r : BackwardBoundary) (a : BackwardAInput r)
  (b : BackwardBInput r)
  (p : eq (r .s0 .A) (r .s0 .e .fro (b .fst)) (a .fst))
  (q : eq (r .s1 .A) (r .s1 .e .fro (b .snd)) (a .snd))
  : BackwardState
  ≔ (
  A ≔ r .s2 .A (a .fst) (a .snd),
  B ≔ r .s2 .B (b .fst) (b .snd),
  e ≔
    bridge_equiv_at (r .s0 .A) (r .s1 .A) (r .s0 .B) (r .s1 .B) (r .s2 .A)
      (r .s2 .B) (r .s0 .e) (r .s1 .e) (r .s2 .e) (a .fst) (a .snd)
      (b .fst) (b .snd) p q,
  Bf ≔ r .s2 .Bf .id (b .fst) (b .snd))

def backward_child_at_value (r : BackwardBoundary)
  (z : BackwardBoundaryFibre r) (a : BackwardAInput r)
  (b : BackwardBInput r)
  (p : eq (r .s0 .A) (r .s0 .e .fro (b .fst)) (a .fst))
  (q : eq (r .s1 .A) (r .s1 .e .fro (b .snd)) (a .snd))
  : BackwardFibre (backward_child_at r a b p q)
  ≔ (
  z .fst .id (a .fst) (a .snd),
  id_compare_at (r .s0 .A) (r .s1 .A) (r .s0 .B) (r .s1 .B) (r .s2 .A)
    (r .s2 .B) (r .s0 .e) (r .s1 .e) (r .s2 .e) (r .z0 .fst) (r .z1 .fst)
    (z .fst) (r .s0 .Bf) (r .s1 .Bf) (r .s2 .Bf) (r .z0 .snd) (r .z1 .snd)
    (z .snd) (a .fst) (a .snd) (b .fst) (b .snd) p q)

def BackwardPick (s0 s1 : BackwardState) (s2 : Br BackwardState s0 s1)
  (a0 : s0 .A) (a1 : s1 .A) (a2 : s2 .A a0 a1)
  : Type
  ≔ Selection (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e)
      (s1 .e) (s2 .e) a0 a1 a2

def backward_pick_selected (s0 s1 : BackwardState)
  (s2 : Br BackwardState s0 s1) (a0 : s0 .A) (a1 : s1 .A)
  (a2 : s2 .A a0 a1)
  : BackwardPick s0 s1 s2 a0 a1 a2
  ≔ selected_boundary (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B)
      (s0 .e) (s1 .e) (s2 .e) a0 a1 a2

def backward_pick_required (s0 s1 : BackwardState)
  (s2 : Br BackwardState s0 s1) (b0 : s0 .B) (b1 : s1 .B)
  (b2 : s2 .B b0 b1)
  : BackwardPick s0 s1 s2 (s0 .e .fro b0) (s1 .e .fro b1) (s2 .e .fro b2)
  ≔ required_boundary (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B)
      (s0 .e) (s1 .e) (s2 .e) b0 b1 b2

def backward_pick_path (s0 s1 : BackwardState)
  (s2 : Br BackwardState s0 s1) (b0 : s0 .B) (b1 : s1 .B)
  (b2 : s2 .B b0 b1)
  : eq
      (BackwardPick s0 s1 s2 (s0 .e .fro b0) (s1 .e .fro b1)
         (s2 .e .fro b2)) (backward_pick_required s0 s1 s2 b0 b1 b2)
      (backward_pick_selected s0 s1 s2 (s0 .e .fro b0) (s1 .e .fro b1)
         (s2 .e .fro b2))
  ≔ selection_path (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e)
      (s1 .e) (s2 .e) b0 b1 b2

{` The relative child state retains both arbitrary endpoint witnesses.
The two selections range over the two coordinates of the original input. `}
def backward_selected_relative (r0 r1 : BackwardBoundary)
  (r2 : Br BackwardBoundary r0 r1) (z0 : BackwardBoundaryFibre r0)
  (z1 : BackwardBoundaryFibre r1) (a0 : BackwardAInput r0)
  (a1 : BackwardAInput r1) (a2 : Br BackwardAInput r2 a0 a1)
  (u : BackwardPick (r0 .s0) (r1 .s0) (r2 .s0) (a0 .fst) (a1 .fst)
         (a2 .fst))
  (v : BackwardPick (r0 .s1) (r1 .s1) (r2 .s1) (a0 .snd) (a1 .snd)
         (a2 .snd))
  : BackwardBoundary
  ≔
  let b0 : BackwardBInput r0 ≔ (u .fst .fst, v .fst .fst) in
  let b1 : BackwardBInput r1 ≔ (u .snd .fst .fst, v .snd .fst .fst) in
  let b2 : Br BackwardBInput r2 b0 b1 ≔ (
    u .snd .snd .fst,
    v .snd .snd .fst) in
  (s0 ≔ backward_child_at r0 a0 b0 (u .fst .snd) (v .fst .snd),
   s1 ≔ backward_child_at r1 a1 b1 (u .snd .fst .snd) (v .snd .fst .snd),
   s2 ≔
     rel backward_child_at r2 a2 b2 (u .snd .snd .snd) (v .snd .snd .snd),
   z0 ≔ backward_child_at_value r0 z0 a0 b0 (u .fst .snd) (v .fst .snd),
   z1 ≔
     backward_child_at_value r1 z1 a1 b1 (u .snd .fst .snd)
       (v .snd .fst .snd))

def backward_child_obs_fill (r0 r1 : BackwardBoundary)
  (r2 : Br BackwardBoundary r0 r1) (z0 : BackwardBoundaryFibre r0)
  (z1 : BackwardBoundaryFibre r1) (a0 : BackwardAInput r0)
  (a1 : BackwardAInput r1) (a2 : Br BackwardAInput r2 a0 a1)
  : rel BackwardChildObs r2 a2
      ((backward_observations r0 z0) .children .obs a0)
      ((backward_observations r1 z1) .children .obs a1)
  ≔ (fill_backward_boundary
       (backward_selected_relative r0 r1 r2 z0 z1 a0 a1 a2
          (backward_pick_selected (r0 .s0) (r1 .s0) (r2 .s0) (a0 .fst)
             (a1 .fst) (a2 .fst))
          (backward_pick_selected (r0 .s1) (r1 .s1) (r2 .s1) (a0 .snd)
             (a1 .snd) (a2 .snd)))) .fst

def backward_child_section_fill (r0 r1 : BackwardBoundary)
  (r2 : Br BackwardBoundary r0 r1) (z0 : BackwardBoundaryFibre r0)
  (z1 : BackwardBoundaryFibre r1)
  : Br BackwardChildSection r2 ((backward_observations r0 z0) .children)
      ((backward_observations r1 z1) .children)
  ≔ (
  obs ≔ a ⤇ backward_child_obs_fill r0 r1 r2 z0 z1 a.0 a.1 a.2,
  wit ≔ b ⤇
    let a0 ≔ backward_input_eqv r0 .to b.0 in
    let a1 ≔ backward_input_eqv r1 .to b.1 in
    let a2 ≔ (rel backward_input_eqv r2) .to b.2 in
    let U
      ≔ BackwardPick (r0 .s0) (r1 .s0) (r2 .s0) (a0 .fst) (a1 .fst)
          (a2 .fst) in
    let V
      ≔ BackwardPick (r0 .s1) (r1 .s1) (r2 .s1) (a0 .snd) (a1 .snd)
          (a2 .snd) in
    let D
      ≔ rel BackwardChildObs r2 a2
          ((backward_observations r0 z0) .children .obs a0)
          ((backward_observations r1 z1) .children .obs a1) in
    let H : U → V → D
      ≔ u v ↦
        (fill_backward_boundary
           (backward_selected_relative r0 r1 r2 z0 z1 a0 a1 a2 u v)) .fst
      in
    let u
      ≔ backward_pick_required (r0 .s0) (r1 .s0) (r2 .s0) (b.0 .fst)
          (b.1 .fst) (b.2 .fst) in
    let v
      ≔ backward_pick_required (r0 .s1) (r1 .s1) (r2 .s1) (b.0 .snd)
          (b.1 .snd) (b.2 .snd) in
    let u'
      ≔ backward_pick_selected (r0 .s0) (r1 .s0) (r2 .s0) (a0 .fst)
          (a1 .fst) (a2 .fst) in
    let v'
      ≔ backward_pick_selected (r0 .s1) (r1 .s1) (r2 .s1) (a0 .snd)
          (a1 .snd) (a2 .snd) in
    let p
      ≔ ap_two U V D H u u' v v'
          (backward_pick_path (r0 .s0) (r1 .s0) (r2 .s0) (b.0 .fst)
             (b.1 .fst) (b.2 .fst))
          (backward_pick_path (r0 .s1) (r1 .s1) (r2 .s1) (b.0 .snd)
             (b.1 .snd) (b.2 .snd)) in
    let P : D → Type
      ≔ d ↦
        rel BackwardChildComparison r2 b.2 d
          ((backward_observations r0 z0) .children .wit b.0)
          ((backward_observations r1 z1) .children .wit b.1) in
    outer.tr D P (H u v) (H u' v') p
      ((fill_backward_boundary
          (backward_selected_relative r0 r1 r2 z0 z1 a0 a1 a2 u v)) .snd))

{` All five projectable observations for one direction, including the
dependent child, are now expressed as one candidate step package. `}
def backward_observations_bridge_fill (r0 r1 : BackwardBoundary)
  (r2 : Br BackwardBoundary r0 r1) (z0 : BackwardBoundaryFibre r0)
  (z1 : BackwardBoundaryFibre r1)
  : Br BackwardObservations r2 (backward_observations r0 z0)
      (backward_observations r1 z1)
  ≔ (
  right ≔ backward_right_fill r0 r1 r2 z0 z1,
  left ≔ backward_left_fill r0 r1 r2 z0 z1,
  children ≔ backward_child_section_fill r0 r1 r2 z0 z1)

def backward_first_observations (q : BackwardSquareState)
  : Br BackwardObservations (q .r2) (backward_observations (q .r0) (q .z0))
      (backward_observations (q .r1) (q .z1))
  ≔ backward_observations_bridge_fill (q .r0) (q .r1) (q .r2) (q .z0)
      (q .z1)

def backward_second_observations (q : BackwardSquareState)
  : Br BackwardObservations ((backward_swap_square q) .r2)
      (backward_observations ((backward_swap_square q) .r0)
         ((backward_swap_square q) .z0))
      (backward_observations ((backward_swap_square q) .r1)
         ((backward_swap_square q) .z1))
  ≔ backward_first_observations (backward_swap_square q)
