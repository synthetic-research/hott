import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_iso"
import "../foundations/transfer"
import "../boundary/uniform_local"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/section_lifts"
import "../boundary/fibrant_slices"
import "../boundary/fibrant_sigma"
import "../boundary/fibrant_pi"
import "../boundary/fibrant_domain"
import "../comparison/fibre_step"
import "../comparison/comparison_steps_uniform"
import "../comparison/forward_step_lifts"
import "../comparison/step_input_fibrancy"
import "../comparison/forward_step_fibrant"

{` The chosen slice inhabitants compute to the actual transport/lift
pair, also for nondegenerate input relations. `}
def slice_centre_law (s : SliceState)
  : eq (Slice s) (slice_total s .centre) (slice_choose s)
  ≔ rfl.

def target_slice_centre_law (s : TargetSliceState)
  : eq (TargetSlice s) (target_slice_total s .centre)
      (target_slice_choose s)
  ≔ rfl.

{` Full dependent function lifts compute to the implemented operations
at arbitrary nondegenerate bridges of states. `}
def pi_fibrancy (s : PiState) : isFibrant (PiType s)
  ≔ fibrant_pi (s .A) (s .P) (s .Af) (s .Pf)

def pi_right_law (s0 s1 : PiState) (s2 : Br PiState s0 s1) (f : PiType s0)
  : eq (Pair (PiType s1) (g ↦ rel PiType s2 f g))
      (let h ≔ rel pi_fibrancy s2 in (h .trr f, h .liftr f))
      (pi_right s0 s1 s2 f)
  ≔ rfl.

def pi_left_law (s0 s1 : PiState) (s2 : Br PiState s0 s1) (g : PiType s1)
  : eq (Pair (PiType s0) (f ↦ rel PiType s2 f g))
      (let h ≔ rel pi_fibrancy s2 in (h .trl g, h .liftl g))
      (pi_left s0 s1 s2 g)
  ≔ rfl.

{` XXIII's input projection really is the packed input at depths zero
and one. At variable depth the theorem uses outer equality. `}
def input_zero_law
  : eq (RelativeState → Type) (forward_step_input zero.) ChildInput
  ≔ rfl.

def input_bridge_law
  : eq ((boundary_n (suc. zero.) ForwardStepFamily) .base → Type)
      (forward_step_input (suc. zero.))
      (pack_domain ForwardStepFamily ChildInput)
  ≔ rfl.
