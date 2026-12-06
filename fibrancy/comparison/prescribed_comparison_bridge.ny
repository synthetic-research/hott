import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_iso"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/section_lifts"
import "../boundary/relative_rebase"
import "../boundary/prescribed_bridge"
import "fibre_step"
import "backward_step"
import "comparison_tower"
import "comparison_steps_uniform"
import "endpoint_patch"
import "tower_lifts"
import "forward_step_rebase"
import "backward_step_rebase"

{` At depth zero the mathematical bridge is retained exactly. The
opposite endpoint changes by the specialised XXVIII construction.
No new bridge filler is an input. `}
def forward_fixed_replacement : FixedEndpointReplacement ForwardFamily ≔ (
  target ≔ r w b ↦ forward_replace (forward_step_relative r) w (r .z0) b,
  source ≔ r w a ↦ forward_replace (forward_step_relative r) w a (r .z1))

def backward_fixed_replacement : FixedEndpointReplacement BackwardFamily
  ≔ (
  target ≔ r w b ↦ backward_replace (backward_step_relative r) w (r .z0) b,
  source ≔ r w a ↦ backward_replace (backward_step_relative r) w a (r .z1))

{` A depth-zero section supplies a seed along the actual mathematical
bridge. Both endpoints can be prescribed without using canonical or
back_canonical as the filler. `}
def forward_fill1_from_section (f : FillAt zero. ForwardFamily)
  : FillAt (suc. zero.) ForwardFamily
  ≔ fill_successor_from_replacement zero. ForwardFamily f
      forward_fixed_replacement

def backward_fill1_from_section (f : FillAt zero. BackwardFamily)
  : FillAt (suc. zero.) BackwardFamily
  ≔ fill_successor_from_replacement zero. BackwardFamily f
      backward_fixed_replacement

{` In particular the section algorithm needs only a choice in each
input slice, not Total of the input slice or a full output fibrancy
witness. These shapes and their bridges are arbitrary. `}
def forward_section_right_replace
  (l : LiftOps (ForwardFamily .base) (ForwardFamily .fibre))
  (s0 s1 : SectionShape ForwardFamily)
  (s2 : Br (SectionShape ForwardFamily) s0 s1)
  (pick : (b : s1 .I) → SourceInput (s0 .I) (s1 .I) (s2 .I) b)
  : RightAt (SectionFamily ForwardFamily) s0 s1 s2
  ≔ section_right_replace ForwardFamily l forward_fixed_replacement s0 s1
      s2 pick

def forward_section_left_replace
  (l : LiftOps (ForwardFamily .base) (ForwardFamily .fibre))
  (s0 s1 : SectionShape ForwardFamily)
  (s2 : Br (SectionShape ForwardFamily) s0 s1)
  (pick : (a : s0 .I) → TargetInput (s0 .I) (s1 .I) (s2 .I) a)
  : LeftAt (SectionFamily ForwardFamily) s0 s1 s2
  ≔ section_left_replace ForwardFamily l forward_fixed_replacement s0 s1 s2
      pick

def backward_section_right_replace
  (l : LiftOps (BackwardFamily .base) (BackwardFamily .fibre))
  (s0 s1 : SectionShape BackwardFamily)
  (s2 : Br (SectionShape BackwardFamily) s0 s1)
  (pick : (b : s1 .I) → SourceInput (s0 .I) (s1 .I) (s2 .I) b)
  : RightAt (SectionFamily BackwardFamily) s0 s1 s2
  ≔ section_right_replace BackwardFamily l backward_fixed_replacement s0 s1
      s2 pick

def backward_section_left_replace
  (l : LiftOps (BackwardFamily .base) (BackwardFamily .fibre))
  (s0 s1 : SectionShape BackwardFamily)
  (s2 : Br (SectionShape BackwardFamily) s0 s1)
  (pick : (a : s0 .I) → TargetInput (s0 .I) (s1 .I) (s2 .I) a)
  : LeftAt (SectionFamily BackwardFamily) s0 s1 s2
  ≔ section_left_replace BackwardFamily l backward_fixed_replacement s0 s1
      s2 pick

{` Apply the witness construction to the actual projected Step
packages. Unlike the earlier depth-zero probe, this does not supply
FixedTransport by a full next-depth filler. The same-depth lift is
an explicit input; no claim that its existing implementation avoids
all older bridge constructions is made. `}
def forward_step_lifts_from_replacement
  (l : LiftOps (ForwardFamily .base) (ForwardFamily .fibre))
  : LiftOps (ForwardStepFamily .base) (ForwardStepFamily .fibre)
  ≔ forward_step_rebase_lifts zero. l
      (fixed_transport_from_replacement ForwardFamily l
         forward_fixed_replacement)

def backward_step_lifts_from_replacement
  (l : LiftOps (BackwardFamily .base) (BackwardFamily .fibre))
  : LiftOps (BackwardStepFamily .base) (BackwardStepFamily .fibre)
  ≔ backward_step_rebase_lifts zero. l
      (fixed_transport_from_replacement BackwardFamily l
         backward_fixed_replacement)
