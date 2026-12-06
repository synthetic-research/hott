import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/boundary_axes"
import "comparison_tower"

def cube_dimension_two : Dim ≔ suc. (suc. zero.)

def cube_dimension_three : Dim ≔ suc. cube_dimension_two

def ForwardCubeBoundary : Type
  ≔ (boundary_n cube_dimension_three ForwardFamily) .base

def ForwardSquareFirst (r : BoundaryBase (boundary_family ForwardFamily))
  : Type
  ≔ Br (s ↦ Br isFibrant (s .s2 .B) (s .z0 .fst) (s .z1 .fst)) (r .s2)
      (r .z0 .fst) (r .z1 .fst)

def ForwardCubeFirst (q : ForwardCubeBoundary) : Type
  ≔ Br (r ↦ ForwardSquareFirst r) (q .s2) (q .z0 .fst) (q .z1 .fst)

def forward_cube_swap12 (q : ForwardCubeBoundary) : ForwardCubeBoundary ≔ (
  s0 ≔ swap_boundary_base ForwardFamily (q .s0),
  s1 ≔ swap_boundary_base ForwardFamily (q .s1),
  s2 ≔ rel (swap_boundary_base ForwardFamily) (q .s2),
  z0 ≔ sym (q .z0),
  z1 ≔ sym (q .z1))

def forward_cube_swap23 (q : ForwardCubeBoundary) : ForwardCubeBoundary
  ≔ swap_boundary_base (boundary_family ForwardFamily) q

{` A section at depth two gives a seed over the actual outermost base
bridge. Its two selected square endpoints need not be the prescribed
ones. Only its methods in that axis are used in the assembly. `}
def forward_cube_seed (f : FillAt cube_dimension_two ForwardFamily)
  (q : ForwardCubeBoundary)
  : Br ((boundary_n cube_dimension_two ForwardFamily) .fibre) (q .s2)
      (f (q .s0)) (f (q .s1))
  ≔ rel f (q .s2)

{` Rotate each present axis to the outside, take the higher action of
the section, and rotate its selected methods back. The fresh methods
are supplied by an existing first witness at the exact boundary. `}
def forward_cube_seed_first (f : FillAt cube_dimension_two ForwardFamily)
  (q : ForwardCubeBoundary) (w : ForwardCubeFirst q)
  : ForwardCubeFirst q
  ≔ [
| .trr.1 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .fst)⁽³¹²⁾) .trr.1 b.22
| .trl.1 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .fst)⁽³¹²⁾) .trl.1 b.22
| .liftr.1 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .fst)⁽³¹²⁾) .liftr.1 b.22
| .liftl.1 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .fst)⁽³¹²⁾) .liftl.1 b.22
| .id.1 ↦ b c ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .fst)⁽³¹²⁾) .id.1 b.22 c.22
| .trr.2 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .fst)⁽¹³²⁾) .trr.2 b.22
| .trl.2 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .fst)⁽¹³²⁾) .trl.2 b.22
| .liftr.2 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .fst)⁽¹³²⁾) .liftr.2 b.22
| .liftl.2 ↦ b ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .fst)⁽¹³²⁾) .liftl.2 b.22
| .id.2 ↦ b c ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .fst)⁽¹³²⁾) .id.2 b.22
      c.22
| .trr.3 ↦ b ⤇ (forward_cube_seed f q .fst) .trr.3 b.22
| .trl.3 ↦ b ⤇ (forward_cube_seed f q .fst) .trl.3 b.22
| .liftr.3 ↦ b ⤇ (forward_cube_seed f q .fst) .liftr.3 b.22
| .liftl.3 ↦ b ⤇ (forward_cube_seed f q .fst) .liftl.3 b.22
| .id.3 ↦ b c ⤇ (forward_cube_seed f q .fst) .id.3 b.22 c.22
| .trr.p ⤇ b ⤇ w.2⁽⁴¹²³⁾ .trr.1 b.222
| .trl.p ⤇ b ⤇ w.2⁽⁴¹²³⁾ .trl.1 b.222
| .liftr.p ⤇ b ⤇ w.2⁽⁴¹²³⁾ .liftr.1 b.222
| .liftl.p ⤇ b ⤇ w.2⁽⁴¹²³⁾ .liftl.1 b.222
| .id.p ⤇ b c ⤇ w.2⁽⁴¹²³⁾ .id.1 b.222 c.222]

def ForwardRelativeCode (r : BoundaryBase ForwardFamily)
  (v : Br isFibrant (r .s2 .B) (r .z0 .fst) (r .z1 .fst))
  : Type
  ≔ Br FibrancyComparison (r .s2 .A) (r .s2 .B) (r .s2 .e) (r .s2 .Af) v
      (r .z0 .snd) (r .z1 .snd)

def ForwardSquareCode (r : BoundaryBase (boundary_family ForwardFamily))
  (v : ForwardSquareFirst r)
  : Type
  ≔ rel ForwardRelativeCode (r .s2) v (r .z0 .snd) (r .z1 .snd)

def ForwardCubeCode (q : ForwardCubeBoundary) (v : ForwardCubeFirst q)
  : Type
  ≔ rel ForwardSquareCode (q .s2) v (q .z0 .snd) (q .z1 .snd)

def ForwardCubeFibre (q : ForwardCubeBoundary) : Type
  ≔ (boundary_n cube_dimension_three ForwardFamily) .fibre q

{` The comparison methods use the same directional seeds as the first
component. The fresh comparison methods use the original full witness.
In particular the dependent lift and child types are checked against
the newly assembled first, not against the old first. `}
def forward_cube_seed_code (f : FillAt cube_dimension_two ForwardFamily)
  (q : ForwardCubeBoundary) (w : ForwardCubeFibre q)
  : ForwardCubeCode q (forward_cube_seed_first f q (w .fst))
  ≔ [
| .trr.1 ↦ a ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .snd)⁽³¹²⁾) .trr.1 a.22
| .trl.1 ↦ a ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .snd)⁽³¹²⁾) .trl.1 a.22
| .liftr.1 ↦ a ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .snd)⁽³¹²⁾) .liftr.1 a.22
| .liftl.1 ↦ a ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .snd)⁽³¹²⁾) .liftl.1 a.22
| .id.1 ↦ b c ⤇
    ((forward_cube_seed f (forward_cube_swap23 (forward_cube_swap12 q))
        .snd)⁽³¹²⁾) .id.1 b.22 c.22
| .trr.2 ↦ a ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .snd)⁽¹³²⁾) .trr.2 a.22
| .trl.2 ↦ a ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .snd)⁽¹³²⁾) .trl.2 a.22
| .liftr.2 ↦ a ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .snd)⁽¹³²⁾) .liftr.2 a.22
| .liftl.2 ↦ a ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .snd)⁽¹³²⁾) .liftl.2 a.22
| .id.2 ↦ b c ⤇
    ((forward_cube_seed f (forward_cube_swap23 q) .snd)⁽¹³²⁾) .id.2 b.22
      c.22
| .trr.3 ↦ a ⤇ (forward_cube_seed f q .snd) .trr.3 a.22
| .trl.3 ↦ a ⤇ (forward_cube_seed f q .snd) .trl.3 a.22
| .liftr.3 ↦ a ⤇ (forward_cube_seed f q .snd) .liftr.3 a.22
| .liftl.3 ↦ a ⤇ (forward_cube_seed f q .snd) .liftl.3 a.22
| .id.3 ↦ b c ⤇ (forward_cube_seed f q .snd) .id.3 b.22 c.22
| .trr.p ⤇ a ⤇ (w.2 .snd)⁽⁴¹²³⁾ .trr.1 a.222
| .trl.p ⤇ a ⤇ (w.2 .snd)⁽⁴¹²³⁾ .trl.1 a.222
| .liftr.p ⤇ a ⤇ (w.2 .snd)⁽⁴¹²³⁾ .liftr.1 a.222
| .liftl.p ⤇ a ⤇ (w.2 .snd)⁽⁴¹²³⁾ .liftl.1 a.222
| .id.p ⤇ b c ⤇ (w.2 .snd)⁽⁴¹²³⁾ .id.1 b.222 c.222]

{` Conditional assembly only: w is a full existing cube witness.
This does not supply the missing fresh methods from a square section. `}
def forward_cube_seed_assembly
  (f : FillAt cube_dimension_two ForwardFamily) (q : ForwardCubeBoundary)
  (w : ForwardCubeFibre q)
  : ForwardCubeFibre q
  ≔ (forward_cube_seed_first f q (w .fst), forward_cube_seed_code f q w)
