import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/tower_lifts"
import "hereditary_inhabitance"
import "boundary_tower"
import "uniform_selection"
import "boundary_rep"
import "section_lifts"

{` Keep an endpoint state and witness fixed throughout the transport.
These are subfamilies of the actual full relative boundary family. `}
def FixedTargetBoundary (G : Family) (s : G .base) (b : G .fibre s) : Type
  ≔ sig (
  source : G .base,
  edge : Br (G .base) source s,
  value : G .fibre source )

def FixedSourceBoundary (G : Family) (s : G .base) (a : G .fibre s) : Type
  ≔ sig (
  target : G .base,
  edge : Br (G .base) s target,
  value : G .fibre target )

def right_boundary (G : Family) (s : G .base) (b : G .fibre s)
  (r : FixedTargetBoundary G s b)
  : BoundaryBase G
  ≔ (s0 ≔ r .source, s1 ≔ s, s2 ≔ r .edge, z0 ≔ r .value, z1 ≔ b)

def left_boundary (G : Family) (s : G .base) (a : G .fibre s)
  (r : FixedSourceBoundary G s a)
  : BoundaryBase G
  ≔ (s0 ≔ s, s1 ≔ r .target, s2 ≔ r .edge, z0 ≔ a, z1 ≔ r .value)

def FixedTargetFamily (G : Family) (s : G .base) (b : G .fibre s) : Family
  ≔ (
  base ≔ FixedTargetBoundary G s b,
  fibre ≔ r ↦ BoundaryFibre G (right_boundary G s b r))

def FixedSourceFamily (G : Family) (s : G .base) (a : G .fibre s) : Family
  ≔ (
  base ≔ FixedSourceBoundary G s a,
  fibre ≔ r ↦ BoundaryFibre G (left_boundary G s a r))

{` Only backwards transport of the relative witness along the actual
bridge of these fixed-endpoint states is required. Retain its entire
higher lift, rather than just the new relative witness. `}
def FixedEndpointLift (G : Family) : Type ≔ sig (
  right : (s : G .base) (b : G .fibre s) (r t : FixedTargetBoundary G s b)
          (p : Br (FixedTargetBoundary G s b) r t)
          → LeftLiftAt (FixedTargetFamily G s b) r t p,
  left : (s : G .base) (a : G .fibre s) (r t : FixedSourceBoundary G s a)
         (p : Br (FixedSourceBoundary G s a) r t)
         → LeftLiftAt (FixedSourceFamily G s a) r t p )

def fixed_endpoint_lift_from_relative_lifts (G : Family)
  (l : LiftOps (BoundaryBase G) (BoundaryFibre G))
  : FixedEndpointLift G
  ≔ (
  right ≔ s b r t p ↦
    l .left (right_boundary G s b r) (right_boundary G s b t)
      (rel (right_boundary G s b) p),
  left ≔ s a r t p ↦
    l .left (left_boundary G s a r) (left_boundary G s a t)
      (rel (left_boundary G s a) p))

{` Only the transported relative witness is consumed by the section
algorithm. No higher lift for that witness is required. `}
def FixedEndpointTransport (G : Family) : Type ≔ sig (
  right : (s : G .base) (b : G .fibre s) (r t : FixedTargetBoundary G s b)
          (p : Br (FixedTargetBoundary G s b) r t) →
          (FixedTargetFamily G s b) .fibre t
          → (FixedTargetFamily G s b) .fibre r,
  left : (s : G .base) (a : G .fibre s) (r t : FixedSourceBoundary G s a)
         (p : Br (FixedSourceBoundary G s a) r t) →
         (FixedSourceFamily G s a) .fibre t
         → (FixedSourceFamily G s a) .fibre r )

def fixed_endpoint_transport_from_lift (G : Family)
  (h : FixedEndpointLift G)
  : FixedEndpointTransport G
  ≔ (
  right ≔ s b r t p w ↦ h .right s b r t p w .fst,
  left ≔ s a r t p w ↦ h .left s a r t p w .fst)

def fixed_endpoint_transport_from_relative_fill (G : Family)
  (f : FillAt (suc. zero.) G)
  : FixedEndpointTransport G
  ≔ (
  right ≔ s b r t p w ↦ f (right_boundary G s b r),
  left ≔ s a r t p w ↦ f (left_boundary G s a r))

{` Section extensions using exactly ordinary lifts and restricted
relative transport. No isFibrant of the pointwise output is an input. `}
def section_right_inner_value (G : Family)
  (l : LiftOps (G .base) (G .fibre)) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1)
  (t : (b : s1 .I) → Hereditary (SourceInput (s0 .I) (s1 .I) (s2 .I) b))
  (f : SectionValue G s0)
  : SectionValue G s1
  ≔ b ↦
  let v ≔ t b .centre in
  section_right_point G l s0 s1 s2 b v (f (v .fst)) .fst

def section_right_inner (G : Family) (l : LiftOps (G .base) (G .fibre))
  (h : FixedEndpointTransport G) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1)
  (t : (b : s1 .I) → Hereditary (SourceInput (s0 .I) (s1 .I) (s2 .I) b))
  : RightLiftAt (SectionFamily G) s0 s1 s2
  ≔ f ↦
  let g ≔ section_right_inner_value G l s0 s1 s2 t f in
  (g,
   i ⤇
     let b ≔ i.1 in
     let v ≔ t b .centre in
     let u : SourceInput (s0 .I) (s1 .I) (s2 .I) b ≔ (i.0, i.2) in
     let p ≔ (rel (t b) .id u v) .centre in
     let k
       : SourceInput (s0 .I) (s1 .I) (s2 .I) b
         → FixedTargetBoundary G (s1 .state b) (g b) ≔ z ↦ (
       source ≔ s0 .state (z .fst),
       edge ≔ s2 .state (z .snd),
       value ≔ f (z .fst)) in
     let w ≔ section_right_point G l s0 s1 s2 b v (f (v .fst)) .snd in
     h .right (s1 .state b) (g b) (k u) (k v) (rel k p) w)

def section_left_inner_value (G : Family)
  (l : LiftOps (G .base) (G .fibre)) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1)
  (t : (a : s0 .I) → Hereditary (TargetInput (s0 .I) (s1 .I) (s2 .I) a))
  (g : SectionValue G s1)
  : SectionValue G s0
  ≔ a ↦
  let v ≔ t a .centre in
  section_left_point G l s0 s1 s2 a v (g (v .fst)) .fst

def section_left_inner (G : Family) (l : LiftOps (G .base) (G .fibre))
  (h : FixedEndpointTransport G) (s0 s1 : SectionShape G)
  (s2 : Br (SectionShape G) s0 s1)
  (t : (a : s0 .I) → Hereditary (TargetInput (s0 .I) (s1 .I) (s2 .I) a))
  : LeftLiftAt (SectionFamily G) s0 s1 s2
  ≔ g ↦
  let f ≔ section_left_inner_value G l s0 s1 s2 t g in
  (f,
   i ⤇
     let a ≔ i.0 in
     let v ≔ t a .centre in
     let u : TargetInput (s0 .I) (s1 .I) (s2 .I) a ≔ (i.1, i.2) in
     let p ≔ (rel (t a) .id u v) .centre in
     let k
       : TargetInput (s0 .I) (s1 .I) (s2 .I) a
         → FixedSourceBoundary G (s0 .state a) (f a) ≔ z ↦ (
       target ≔ s1 .state (z .fst),
       edge ≔ s2 .state (z .snd),
       value ≔ g (z .fst)) in
     let w ≔ section_left_point G l s0 s1 s2 a v (g (v .fst)) .snd in
     h .left (s0 .state a) (f a) (k u) (k v) (rel k p) w)
