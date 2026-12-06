import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/tower_lifts"
import "hereditary_inhabitance"
import "boundary_tower"
import "section_lifts"

{` The whole lift choice over one fixed target input, not just the
chosen target value. The source section is prescribed throughout. `}
def RightChoice (G : Family) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1) (f : SectionValue G s0) (b : s1 .I)
  (u : SourceInput (s0 .I) (s1 .I) (s2 .I) b)
  : Type
  ≔ Pair (G .fibre (s1 .state b))
      (v ↦ rel (G .fibre) (s2 .state (u .snd)) (f (u .fst)) v)

def right_choice (G : Family) (l : LiftOps (G .base) (G .fibre))
  (s0 s1 : SectionShape G) (s2 : Br (SectionShape G) s0 s1)
  (f : SectionValue G s0) (b : s1 .I)
  (u : SourceInput (s0 .I) (s1 .I) (s2 .I) b)
  : RightChoice G s0 s1 s2 f b u
  ≔ section_right_point G l s0 s1 s2 b u (f (u .fst))

def LeftChoice (G : Family) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1) (g : SectionValue G s1) (a : s0 .I)
  (u : TargetInput (s0 .I) (s1 .I) (s2 .I) a)
  : Type
  ≔ Pair (G .fibre (s0 .state a))
      (v ↦ rel (G .fibre) (s2 .state (u .snd)) v (g (u .fst)))

def left_choice (G : Family) (l : LiftOps (G .base) (G .fibre))
  (s0 s1 : SectionShape G) (s2 : Br (SectionShape G) s0 s1)
  (g : SectionValue G s1) (a : s0 .I)
  (u : TargetInput (s0 .I) (s1 .I) (s2 .I) a)
  : LeftChoice G s0 s1 s2 g a u
  ≔ section_left_point G l s0 s1 s2 a u (g (u .fst))

{` Parametricity carries both the chosen endpoint and the lift witness
along the input contraction. The target edge is a bridge, not an
outer equality or a degenerate edge. `}
def right_choice_square (G : Family) (l : LiftOps (G .base) (G .fibre))
  (s0 s1 : SectionShape G) (s2 : Br (SectionShape G) s0 s1)
  (f : SectionValue G s0) (b : s1 .I)
  (t : Hereditary (SourceInput (s0 .I) (s1 .I) (s2 .I) b))
  (u : SourceInput (s0 .I) (s1 .I) (s2 .I) b)
  : Pair (Br (SourceInput (s0 .I) (s1 .I) (s2 .I) b) u (t .centre))
      (p ↦
       rel (RightChoice G s0 s1 s2 f b) p (right_choice G l s0 s1 s2 f b u)
         (right_choice G l s0 s1 s2 f b (t .centre)))
  ≔
  let p ≔ (rel t .id u (t .centre)) .centre in
  (p, rel (right_choice G l s0 s1 s2 f b) p)

def left_choice_square (G : Family) (l : LiftOps (G .base) (G .fibre))
  (s0 s1 : SectionShape G) (s2 : Br (SectionShape G) s0 s1)
  (g : SectionValue G s1) (a : s0 .I)
  (t : Hereditary (TargetInput (s0 .I) (s1 .I) (s2 .I) a))
  (u : TargetInput (s0 .I) (s1 .I) (s2 .I) a)
  : Pair (Br (TargetInput (s0 .I) (s1 .I) (s2 .I) a) u (t .centre))
      (p ↦
       rel (LeftChoice G s0 s1 s2 g a) p (left_choice G l s0 s1 s2 g a u)
         (left_choice G l s0 s1 s2 g a (t .centre)))
  ≔
  let p ≔ (rel t .id u (t .centre)) .centre in
  (p, rel (left_choice G l s0 s1 s2 g a) p)
