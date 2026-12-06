import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/tower_lifts"
import "boundary_tower"
import "boundary_rep"
import "split_sections"
import "section_lifts"
import "fixed_endpoint_transport"
import "fibrant_slices"
import "fibrant_split"
import "fibrant_pi"

{` Use the actual pointwise output family, then correct the prescribed
paired source by the full pointwise equivalence law. No funext. `}
def split_section_shape (G : Family) (s : SplitShape G) : SectionShape G
  ≔ (I ≔ s .A, state ≔ s .state)

def split_section_value (G : Family) (s : SplitShape G)
  (f : SplitValue G s)
  : SectionValue G (split_section_shape G s)
  ≔ a ↦ s .rep a .fro (split_at G s f a)

def section_pairs (G : Family) (s : SplitShape G)
  (f : SectionValue G (split_section_shape G s))
  : PairedSection G s
  ≔ a ↦ s .rep a .to (f a)

def split_pairs_right_bridge (G : Family) (s0 s1 : SplitShape G)
  (s2 : Br (SplitShape G) s0 s1) (f : SplitValue G s0)
  (g : SectionValue G (split_section_shape G s1))
  (w : Br (SectionValue G) (rel (split_section_shape G) s2)
         (split_section_value G s0 f) g)
  : Br (PairedSection G) s2 (split_at G s0 f) (section_pairs G s1 g)
  ≔ a ⤇
  let p ≔ s0 .rep a.0 in
  let v ≔ split_at G s0 f a.0 in
  let q ≔ section_pairs G s1 g a.1 in
  outer.tr (PairAt G s0 a.0) (x ↦ (rel (PairAt G) s2 a.2) x q)
    (p .to (p .fro v)) v (p .to_fro v) ((s2 .rep a.2) .to (w a.2))

def split_pairs_left_bridge (G : Family) (s0 s1 : SplitShape G)
  (s2 : Br (SplitShape G) s0 s1)
  (f : SectionValue G (split_section_shape G s0)) (g : SplitValue G s1)
  (w : Br (SectionValue G) (rel (split_section_shape G) s2) f
         (split_section_value G s1 g))
  : Br (PairedSection G) s2 (section_pairs G s0 f) (split_at G s1 g)
  ≔ a ⤇
  let p ≔ s1 .rep a.1 in
  let v ≔ split_at G s1 g a.1 in
  let q ≔ section_pairs G s0 f a.0 in
  outer.tr (PairAt G s1 a.1) (x ↦ (rel (PairAt G) s2 a.2) q x)
    (p .to (p .fro v)) v (p .to_fro v) ((s2 .rep a.2) .to (w a.2))

def split_right_lift (G : Family) (l : LiftOps (G .base) (G .fibre))
  (h : FixedEndpointTransport G) (s0 s1 : SplitShape G)
  (s2 : Br (SplitShape G) s0 s1) (af0 : isFibrant (s0 .A))
  (af1 : isFibrant (s1 .A)) (af2 : Br isFibrant (s2 .A) af0 af1)
  : RightLiftAt (SplitFamily G) s0 s1 s2
  ≔ f ↦
  let w
    ≔ section_right_inner G l h (split_section_shape G s0)
        (split_section_shape G s1) (rel (split_section_shape G) s2)
        (b ↦
         slice_hereditary
           (A ≔ s0 .A,
            B ≔ s1 .A,
            R ≔ s2 .A,
            Af ≔ af0,
            Bf ≔ af1,
            Rf ≔ af2,
            b ≔ b)) (split_section_value G s0 f) in
  let k ≔ section_pairs G s1 (w .fst) in
  let g ≔ split_from_pairs G s1 k in
  let p ≔ split_pairs_right_bridge G s0 s1 s2 f (w .fst) (w .snd) in
  let r : BoundaryBase (SplitFamily G) ≔ (
    s0 ≔ s0,
    s1 ≔ s1,
    s2 ≔ s2,
    z0 ≔ f,
    z1 ≔ g) in
  let v
    ≔ split_from_pairs (boundary_family G) (split_boundary_shape G r)
        (split_right_pairs G s0 s1 s2 f k p) in
  (g, split_boundary_eqv G r .to v)

def split_left_lift (G : Family) (l : LiftOps (G .base) (G .fibre))
  (h : FixedEndpointTransport G) (s0 s1 : SplitShape G)
  (s2 : Br (SplitShape G) s0 s1) (af0 : isFibrant (s0 .A))
  (af1 : isFibrant (s1 .A)) (af2 : Br isFibrant (s2 .A) af0 af1)
  : LeftLiftAt (SplitFamily G) s0 s1 s2
  ≔ g ↦
  let w
    ≔ section_left_inner G l h (split_section_shape G s0)
        (split_section_shape G s1) (rel (split_section_shape G) s2)
        (a ↦
         target_slice_hereditary
           (A ≔ s0 .A,
            B ≔ s1 .A,
            R ≔ s2 .A,
            Af ≔ af0,
            Bf ≔ af1,
            Rf ≔ af2,
            a ≔ a)) (split_section_value G s1 g) in
  let k ≔ section_pairs G s0 (w .fst) in
  let f ≔ split_from_pairs G s0 k in
  let p ≔ split_pairs_left_bridge G s0 s1 s2 (w .fst) g (w .snd) in
  let r : BoundaryBase (SplitFamily G) ≔ (
    s0 ≔ s0,
    s1 ≔ s1,
    s2 ≔ s2,
    z0 ≔ f,
    z1 ≔ g) in
  let v
    ≔ split_from_pairs (boundary_family G) (split_boundary_shape G r)
        (split_left_pairs G s0 s1 s2 k g p) in
  (f, split_boundary_eqv G r .to v)
