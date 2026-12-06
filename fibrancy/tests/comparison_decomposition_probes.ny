import "../foundations/outer_fragment"
import "../foundations/fibrancy_transfer"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../comparison/comparison_tower"
import "../comparison/forward"
import "../comparison/backward"
import "../comparison/fresh_first_factor"
import "../comparison/comparison_decomposition"

{` The code has the original FibrancyComparison boundary type, with the
prescribed second witnesses, at both concrete regression depths. No
historical choice of a canonical first filler is needed. `}
def ForwardBridgeCode (r : BoundaryBase ForwardFamily)
  (v : ForwardFirstAt (suc. zero.) r)
  : Type
  ≔ Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af) v
      (r .z0 .snd) (r .z1 .snd)

def BackwardBridgeCode (r : BoundaryBase BackwardFamily)
  (v : BackwardFirstAt (suc. zero.) r)
  : Type
  ≔ Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e) v (r .s2 .Bf)
      (r .z0 .snd) (r .z1 .snd)

def forward_bridge_code_law (r : BoundaryBase ForwardFamily)
  (v : ForwardFirstAt (suc. zero.) r)
  : eq Type (ForwardCodeAt (suc. zero.) r v) (ForwardBridgeCode r v)
  ≔ rfl.

def backward_bridge_code_law (r : BoundaryBase BackwardFamily)
  (v : BackwardFirstAt (suc. zero.) r)
  : eq Type (BackwardCodeAt (suc. zero.) r v) (BackwardBridgeCode r v)
  ≔ rfl.

def forward_square_code_law
  (r : BoundaryBase (boundary_family ForwardFamily))
  (v : ForwardFirstAt (suc. (suc. zero.)) r)
  : eq Type (ForwardCodeAt (suc. (suc. zero.)) r v)
      (rel ForwardBridgeCode (r .s2) v (r .z0 .snd) (r .z1 .snd))
  ≔ rfl.

def backward_square_code_law
  (r : BoundaryBase (boundary_family BackwardFamily))
  (v : BackwardFirstAt (suc. (suc. zero.)) r)
  : eq Type (BackwardCodeAt (suc. (suc. zero.)) r v)
      (rel BackwardBridgeCode (r .s2) v (r .z0 .snd) (r .z1 .snd))
  ≔ rfl.

{` The forward map of each decomposition really projects the actual
witness into its two components at the square depth. `}
def forward_square_unpack_law
  (r : BoundaryBase (boundary_family ForwardFamily))
  (z : BoundaryFibre (boundary_family ForwardFamily) r)
  : eq
      (Pair (ForwardFirstAt (suc. (suc. zero.)) r)
         (ForwardCodeAt (suc. (suc. zero.)) r))
      (forward_unpack (suc. (suc. zero.)) r .to z) (z .fst, z .snd)
  ≔ rfl.

def backward_square_unpack_law
  (r : BoundaryBase (boundary_family BackwardFamily))
  (z : BoundaryFibre (boundary_family BackwardFamily) r)
  : eq
      (Pair (BackwardFirstAt (suc. (suc. zero.)) r)
         (BackwardCodeAt (suc. (suc. zero.)) r))
      (backward_unpack (suc. (suc. zero.)) r .to z) (z .fst, z .snd)
  ≔ rfl.
