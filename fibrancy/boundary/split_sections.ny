import "../comparison/local_boundary"
import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "../comparison/hereditary_criterion"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"

{` A split observation/comparison section. Its pointwise pair over A is
represented by a fibre of G. No Hereditary witness is included in a shape. `}
def SplitShape (G : Family) : Type ≔ sig (
  A : Type,
  B : Type,
  e : Eqv A B,
  O : B → Type,
  Code : (a : A) → O (e .to a) → Type,
  state : A → G .base,
  rep : (a : A) → Eqv (G .fibre (state a)) (Pair (O (e .to a)) (Code a)) )

def SplitValue (G : Family) (s : SplitShape G) : Type ≔ sig (
  obs : (b : s .B) → s .O b,
  wit : (a : s .A) → s .Code a (obs (s .e .to a)) )

def SplitFamily (G : Family) : Family ≔ (
  base ≔ SplitShape G,
  fibre ≔ SplitValue G)

def split_at (G : Family) (s : SplitShape G) (v : SplitValue G s)
  (a : s .A)
  : Pair (s .O (s .e .to a)) (s .Code a)
  ≔ (v .obs (s .e .to a), v .wit a)

def split_point (G : Family) (f : FillAt zero. G) (s : SplitShape G)
  (a : s .A)
  : Pair (s .O (s .e .to a)) (s .Code a)
  ≔ s .rep a .to (f (s .state a))

def split_obs (G : Family) (f : FillAt zero. G) (s : SplitShape G)
  (b : s .B)
  : s .O b
  ≔ outer.tr (s .B) (s .O) (s .e .to (s .e .fro b)) b (s .e .to_fro b)
      (split_point G f s (s .e .fro b) .fst)

def split_wit (G : Family) (f : FillAt zero. G) (s : SplitShape G)
  (a : s .A)
  : s .Code a (split_obs G f s (s .e .to a))
  ≔
  let p
    ≔ image_coherence (s .A) (s .B) (s .e .to) (s .O)
        (a ↦ split_point G f s a .fst) (s .e .fro (s .e .to a)) a
        (s .e .fro_to a) (s .e .to_fro (s .e .to a)) (s .e .to_fro_to a) in
  outer.tr (s .O (s .e .to a)) (s .Code a) (split_point G f s a .fst)
    (split_obs G f s (s .e .to a))
    (eq.inv (s .O (s .e .to a)) (split_obs G f s (s .e .to a))
       (split_point G f s a .fst) p) (split_point G f s a .snd)

def split_choose (G : Family) (f : FillAt zero. G)
  : FillAt zero. (SplitFamily G)
  ≔ s ↦ (obs ≔ split_obs G f s, wit ≔ split_wit G f s)

{` The transformed shape carries the actual supplied endpoint sections.
Pointwise states at the new depth have the prescribed endpoint pairs. `}
def split_boundary_shape (G : Family) (r : BoundaryBase (SplitFamily G))
  : SplitShape (boundary_family G)
  ≔
  let s0 ≔ r .s0 in
  let s1 ≔ r .s1 in
  let s2 ≔ r .s2 in
  let v0 ≔ r .z0 in
  let v1 ≔ r .z1 in
  (A ≔ Inputs (s0 .A) (s1 .A) (s2 .A),
   B ≔ Inputs (s0 .B) (s1 .B) (s2 .B),
   e ≔
     input_eqv (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e)
       (s1 .e) (s2 .e),
   O ≔ b ↦ s2 .O (b .snd) (v0 .obs (b .fst .fst)) (v1 .obs (b .fst .snd)),
   Code ≔ a z ↦
     s2 .Code (a .snd) z (v0 .wit (a .fst .fst)) (v1 .wit (a .fst .snd)),
   state ≔ a ↦
     let a0 ≔ a .fst .fst in
     let a1 ≔ a .fst .snd in
     (s0 ≔ s0 .state a0,
      s1 ≔ s1 .state a1,
      s2 ≔ s2 .state (a .snd),
      z0 ≔ s0 .rep a0 .fro (split_at G s0 v0 a0),
      z1 ≔ s1 .rep a1 .fro (split_at G s1 v1 a1)),
   rep ≔ a ↦
     let a0 ≔ a .fst .fst in
     let a1 ≔ a .fst .snd in
     let a2 ≔ a .snd in
     let X0 ≔ s0 .O (s0 .e .to a0) in
     let X1 ≔ s1 .O (s1 .e .to a1) in
     let X2 ≔ s2 .O (s2 .e .to a2) in
     let P0 ≔ s0 .Code a0 in
     let P1 ≔ s1 .Code a1 in
     let P2 ≔ s2 .Code a2 in
     let w0 ≔ split_at G s0 v0 a0 in
     let w1 ≔ split_at G s1 v1 a1 in
     let Y0 ≔ G .fibre (s0 .state a0) in
     let Y1 ≔ G .fibre (s1 .state a1) in
     let Y2 ≔ rel (G .fibre) (s2 .state a2) in
     let e0 ≔ s0 .rep a0 in
     let e1 ≔ s1 .rep a1 in
     let e2 ≔ s2 .rep a2 in
     compose_eqv (Y2 (e0 .fro w0) (e1 .fro w1)) (rel Pair X2 P2 w0 w1)
       (Pair (X2 (w0 .fst) (w1 .fst)) (x ↦ P2 x (w0 .snd) (w1 .snd)))
       (bridge_equiv Y0 Y1 Y2 (Pair X0 P0) (Pair X1 P1) (rel Pair X2 P2) e0
          e1 e2 w0 w1)
       (pair_bridge_eqv X0 X1 X2 P0 P1 P2 (w0 .fst) (w1 .fst) (w0 .snd)
          (w1 .snd)))

def split_boundary_eqv (G : Family) (r : BoundaryBase (SplitFamily G))
  : Eqv (SplitValue (boundary_family G) (split_boundary_shape G r))
      (BoundaryFibre (SplitFamily G) r)
  ≔ (
  to ≔ u ↦ (
    obs ≔ b ⤇ u .obs ((b.0, b.1), b.2),
    wit ≔ a ⤇ u .wit ((a.0, a.1), a.2)),
  fro ≔ v ↦ (obs ≔ b ↦ v .obs (b .snd), wit ≔ a ↦ v .wit (a .snd)),
  fro_to ≔ u ↦ rfl.,
  to_fro ≔ v ↦ rfl.,
  to_fro_to ≔ u ↦ rfl.)

def split_boundary_rep (G : Family)
  : Rep (boundary_family (SplitFamily G)) (SplitFamily (boundary_family G))
  ≔ (base ≔ split_boundary_shape G, fibre ≔ split_boundary_eqv G)

def split_rep_n (n : Dim) (G : Family)
  : Rep (boundary_n n (SplitFamily G)) (SplitFamily (boundary_n n G))
  ≔ match n [
| zero. ↦ rep_id (SplitFamily G)
| suc. k ↦
    rep_compose (boundary_family (boundary_n k (SplitFamily G)))
      (boundary_family (SplitFamily (boundary_n k G)))
      (SplitFamily (boundary_family (boundary_n k G)))
      (rep_boundary (boundary_n k (SplitFamily G))
         (SplitFamily (boundary_n k G)) (split_rep_n k G))
      (split_boundary_rep (boundary_n k G))]

{` Uniform finite-depth assembly requires only the filler at that depth.
It does not assume Hereditary or any fillers at greater depths. `}
def split_fill_n (n : Dim) (G : Family) (f : FillAt n G)
  : FillAt n (SplitFamily G)
  ≔ pull_fill (boundary_n n (SplitFamily G)) (SplitFamily (boundary_n n G))
      (split_rep_n n G) (split_choose (boundary_n n G) f)
