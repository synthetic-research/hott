import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "section_lifts"
import "fixed_endpoint_transport"
import "../comparison/tower_lifts"

{` Replace one endpoint of an existing full relative witness, retaining
exactly the prescribed base bridge and the other endpoint. `}
def FixedEndpointReplacement (G : Family) : Type ≔ sig (
  target : (r : BoundaryBase G) → BoundaryFibre G r →
           (b : G .fibre (r .s1))
           → rel (G .fibre) (r .s2) (r .z0) b,
  source : (r : BoundaryBase G) → BoundaryFibre G r →
           (a : G .fibre (r .s0))
           → rel (G .fibre) (r .s2) a (r .z1) )

{` A section at the current depth supplies a seed at the prescribed
base bridge by its actual higher action. No next-depth filler is used. `}
def seed_boundary (G : Family) (f : (s : G .base) → G .fibre s)
  (s0 s1 : G .base) (p : Br (G .base) s0 s1)
  : BoundaryBase G
  ≔ (s0 ≔ s0, s1 ≔ s1, s2 ≔ p, z0 ≔ f s0, z1 ≔ f s1)

def fill_with_endpoint_replacement (G : Family)
  (f : (s : G .base) → G .fibre s) (h : FixedEndpointReplacement G)
  (r : BoundaryBase G)
  : BoundaryFibre G r
  ≔
  let s ≔ seed_boundary G f (r .s0) (r .s1) (r .s2) in
  let w ≔ rel f (r .s2) in
  let a ≔ h .source s w (r .z0) in
  h .target (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ r .z0, z1 ≔ s .z1) a
    (r .z1)

{` This is a sufficient successor construction, not an inhabitant of
its endpoint-replacement hypothesis at arbitrary depth. `}
def fill_successor_from_replacement (n : Dim) (G : Family) (f : FillAt n G)
  (h : FixedEndpointReplacement (boundary_n n G))
  : FillAt (suc. n) G
  ≔ fill_with_endpoint_replacement (boundary_n n G) f h

{` In the section algorithm, first lift at each actual input and then
replace its opposite endpoint by the common chosen output. There is
no transport along varying input states and no inner contraction. `}
def section_right_replace_value (G : Family)
  (l : LiftOps (G .base) (G .fibre)) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1)
  (pick : (b : s1 .I) → SourceInput (s0 .I) (s1 .I) (s2 .I) b)
  (f : SectionValue G s0)
  : SectionValue G s1
  ≔ b ↦ section_right_point G l s0 s1 s2 b (pick b) (f (pick b .fst)) .fst

def section_right_replace (G : Family) (l : LiftOps (G .base) (G .fibre))
  (h : FixedEndpointReplacement G) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1)
  (pick : (b : s1 .I) → SourceInput (s0 .I) (s1 .I) (s2 .I) b)
  : RightLiftAt (SectionFamily G) s0 s1 s2
  ≔ f ↦
  let g ≔ section_right_replace_value G l s0 s1 s2 pick f in
  (g,
   i ⤇
     let w
       ≔ l .right (s0 .state i.0) (s1 .state i.1) (s2 .state i.2) (f i.0)
       in
     h .target
       (s0 ≔ s0 .state i.0,
        s1 ≔ s1 .state i.1,
        s2 ≔ s2 .state i.2,
        z0 ≔ f i.0,
        z1 ≔ w .fst) (w .snd) (g i.1))

def section_left_replace_value (G : Family)
  (l : LiftOps (G .base) (G .fibre)) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1)
  (pick : (a : s0 .I) → TargetInput (s0 .I) (s1 .I) (s2 .I) a)
  (g : SectionValue G s1)
  : SectionValue G s0
  ≔ a ↦ section_left_point G l s0 s1 s2 a (pick a) (g (pick a .fst)) .fst

def section_left_replace (G : Family) (l : LiftOps (G .base) (G .fibre))
  (h : FixedEndpointReplacement G) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1)
  (pick : (a : s0 .I) → TargetInput (s0 .I) (s1 .I) (s2 .I) a)
  : LeftLiftAt (SectionFamily G) s0 s1 s2
  ≔ g ↦
  let f ≔ section_left_replace_value G l s0 s1 s2 pick g in
  (f,
   i ⤇
     let w
       ≔ l .left (s0 .state i.0) (s1 .state i.1) (s2 .state i.2) (g i.1) in
     h .source
       (s0 ≔ s0 .state i.0,
        s1 ≔ s1 .state i.1,
        s2 ≔ s2 .state i.2,
        z0 ≔ w .fst,
        z1 ≔ g i.1) (w .snd) (f i.0))

{` For the previous fixed-transport interface, a local seed at the
actual boundary suffices. The transported input is not consumed;
this is a witness construction, not a transport computation law. `}
def fixed_transport_from_replacement (G : Family)
  (l : LiftOps (G .base) (G .fibre)) (h : FixedEndpointReplacement G)
  : FixedEndpointTransport G
  ≔ (
  right ≔ s b r t p w ↦
    let k ≔ l .right (r .source) s (r .edge) (r .value) in
    h .target
      (s0 ≔ r .source, s1 ≔ s, s2 ≔ r .edge, z0 ≔ r .value, z1 ≔ k .fst)
      (k .snd) b,
  left ≔ s a r t p w ↦
    let k ≔ l .left s (r .target) (r .edge) (r .value) in
    h .source
      (s0 ≔ s, s1 ≔ r .target, s2 ≔ r .edge, z0 ≔ k .fst, z1 ≔ r .value)
      (k .snd) a)
