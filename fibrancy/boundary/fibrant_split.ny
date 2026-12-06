import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/backward_specs"
import "../comparison/local_boundary"
import "hereditary_inhabitance"
import "boundary_tower"
import "boundary_rep"
import "split_sections"
import "dependent_sections"
import "fibrant_pi"
import "section_lifts"

{` Reconstruct the split observation and witness from a section of
complete dependent pairs. Only pointwise outer equalities are used. `}
def PairAt (G : Family) (s : SplitShape G) (a : s .A) : Type
  ≔ Pair (s .O (s .e .to a)) (s .Code a)

def PairedSection (G : Family) (s : SplitShape G) : Type
  ≔ (a : s .A) → PairAt G s a

def paired_obs (G : Family) (s : SplitShape G) (h : PairedSection G s)
  (b : s .B)
  : s .O b
  ≔ outer.tr (s .B) (s .O) (s .e .to (s .e .fro b)) b (s .e .to_fro b)
      (h (s .e .fro b) .fst)

def paired_obs_path (G : Family) (s : SplitShape G) (h : PairedSection G s)
  (a : s .A)
  : eq (s .O (s .e .to a)) (paired_obs G s h (s .e .to a)) (h a .fst)
  ≔ image_coherence (s .A) (s .B) (s .e .to) (s .O) (a ↦ h a .fst)
      (s .e .fro (s .e .to a)) a (s .e .fro_to a)
      (s .e .to_fro (s .e .to a)) (s .e .to_fro_to a)

def paired_wit (G : Family) (s : SplitShape G) (h : PairedSection G s)
  (a : s .A)
  : s .Code a (paired_obs G s h (s .e .to a))
  ≔ outer.tr (s .O (s .e .to a)) (s .Code a) (h a .fst)
      (paired_obs G s h (s .e .to a))
      (eq.inv (s .O (s .e .to a)) (paired_obs G s h (s .e .to a))
         (h a .fst) (paired_obs_path G s h a)) (h a .snd)

def split_from_pairs (G : Family) (s : SplitShape G)
  (h : PairedSection G s)
  : SplitValue G s
  ≔ (obs ≔ paired_obs G s h, wit ≔ paired_wit G s h)

def split_from_pairs_path (G : Family) (s : SplitShape G)
  (h : PairedSection G s) (a : s .A)
  : eq (PairAt G s a) (h a) (split_at G s (split_from_pairs G s h) a)
  ≔ pair_transport_eq (s .O (s .e .to a)) (s .Code a) (h a)
      (paired_obs G s h (s .e .to a))
      (eq.inv (s .O (s .e .to a)) (paired_obs G s h (s .e .to a))
         (h a .fst) (paired_obs_path G s h a))

{` The full pointwise fibrancy includes the higher action of the
representation. No fibrancy of the first projection is assumed. `}
def split_pi_state (G : Family)
  (c : (x : G .base) → isFibrant (G .fibre x)) (s : SplitShape G)
  (af : isFibrant (s .A))
  : PiState
  ≔ (
  A ≔ s .A,
  P ≔ PairAt G s,
  Af ≔ af,
  Pf ≔ a ↦
    forward_transfer (G .fibre (s .state a)) (PairAt G s a) (s .rep a)
      (c (s .state a)))

{` Given a paired section bridge, rebase just the freely chosen
endpoint to the reconstructed split section, pointwise. The boundary
split reconstruction then treats both packed input families. `}
def split_right_pairs (G : Family) (s0 s1 : SplitShape G)
  (s2 : Br (SplitShape G) s0 s1) (f : SplitValue G s0)
  (h : PairedSection G s1)
  (w : Br (PairedSection G) s2 (split_at G s0 f) h)
  : PairedSection (boundary_family G)
      (split_boundary_shape G
         (s0 ≔ s0, s1 ≔ s1, s2 ≔ s2, z0 ≔ f, z1 ≔ split_from_pairs G s1 h))
  ≔ a ↦
  let a0 ≔ a .fst .fst in
  let a1 ≔ a .fst .snd in
  let a2 ≔ a .snd in
  let D ≔ PairAt G s1 a1 in
  let v ≔ split_at G s1 (split_from_pairs G s1 h) a1 in
  let u
    ≔ outer.tr D (q ↦ (rel (PairAt G) s2 a2) (split_at G s0 f a0) q) (h a1)
        v (split_from_pairs_path G s1 h a1) (w a2) in
  (u .fst, u .snd)

def split_left_pairs (G : Family) (s0 s1 : SplitShape G)
  (s2 : Br (SplitShape G) s0 s1) (h : PairedSection G s0)
  (g : SplitValue G s1) (w : Br (PairedSection G) s2 h (split_at G s1 g))
  : PairedSection (boundary_family G)
      (split_boundary_shape G
         (s0 ≔ s0, s1 ≔ s1, s2 ≔ s2, z0 ≔ split_from_pairs G s0 h, z1 ≔ g))
  ≔ a ↦
  let a0 ≔ a .fst .fst in
  let a1 ≔ a .fst .snd in
  let a2 ≔ a .snd in
  let D ≔ PairAt G s0 a0 in
  let v ≔ split_at G s0 (split_from_pairs G s0 h) a0 in
  let u
    ≔ outer.tr D (q ↦ (rel (PairAt G) s2 a2) q (split_at G s1 g a1)) (h a0)
        v (split_from_pairs_path G s0 h a0) (w a2) in
  (u .fst, u .snd)

def split_fibrant_right (G : Family)
  (c : (x : G .base) → isFibrant (G .fibre x)) (s0 s1 : SplitShape G)
  (s2 : Br (SplitShape G) s0 s1) (af0 : isFibrant (s0 .A))
  (af1 : isFibrant (s1 .A)) (af2 : Br isFibrant (s2 .A) af0 af1)
  : RightLiftAt (SplitFamily G) s0 s1 s2
  ≔ f ↦
  let p0 ≔ split_pi_state G c s0 af0 in
  let p1 ≔ split_pi_state G c s1 af1 in
  let p2 ≔ rel (split_pi_state G c) s2 af2 in
  let w ≔ pi_right p0 p1 p2 (split_at G s0 f) in
  let g ≔ split_from_pairs G s1 (w .fst) in
  let r : BoundaryBase (SplitFamily G) ≔ (
    s0 ≔ s0,
    s1 ≔ s1,
    s2 ≔ s2,
    z0 ≔ f,
    z1 ≔ g) in
  let v
    ≔ split_from_pairs (boundary_family G) (split_boundary_shape G r)
        (split_right_pairs G s0 s1 s2 f (w .fst) (w .snd)) in
  (g, split_boundary_eqv G r .to v)

def split_fibrant_left (G : Family)
  (c : (x : G .base) → isFibrant (G .fibre x)) (s0 s1 : SplitShape G)
  (s2 : Br (SplitShape G) s0 s1) (af0 : isFibrant (s0 .A))
  (af1 : isFibrant (s1 .A)) (af2 : Br isFibrant (s2 .A) af0 af1)
  : LeftLiftAt (SplitFamily G) s0 s1 s2
  ≔ g ↦
  let p0 ≔ split_pi_state G c s0 af0 in
  let p1 ≔ split_pi_state G c s1 af1 in
  let p2 ≔ rel (split_pi_state G c) s2 af2 in
  let w ≔ pi_left p0 p1 p2 (split_at G s1 g) in
  let f ≔ split_from_pairs G s0 (w .fst) in
  let r : BoundaryBase (SplitFamily G) ≔ (
    s0 ≔ s0,
    s1 ≔ s1,
    s2 ≔ s2,
    z0 ≔ f,
    z1 ≔ g) in
  let v
    ≔ split_from_pairs (boundary_family G) (split_boundary_shape G r)
        (split_left_pairs G s0 s1 s2 (w .fst) g (w .snd)) in
  (f, split_boundary_eqv G r .to v)
