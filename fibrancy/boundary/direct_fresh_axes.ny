import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "fresh_boundary"
import "parameter_factor"

{` Exchange the complete axis without constructing inverse equivalence
laws in the evaluation path. The maps retain the entire fibre. `}
def interchange_map (G : Family)
  : FamMap (CompleteFamily (boundary_family G))
      (boundary_family (CompleteFamily G))
  ≔ (
  base ≔ interchange_base G,
  fibre ≔ x z ↦ (z .fst, (z .snd .fst, sym (z .snd .snd))))

def interchange_unmap_base (G : Family)
  (r : BoundaryBase (CompleteFamily G))
  : Cell (BoundaryBase G)
  ≔ (
  lo ≔ (
    s0 ≔ r .s0 .lo,
    s1 ≔ r .s1 .lo,
    s2 ≔ r .s2 .lo,
    z0 ≔ r .z0 .fst,
    z1 ≔ r .z1 .fst),
  hi ≔ (
    s0 ≔ r .s0 .hi,
    s1 ≔ r .s1 .hi,
    s2 ≔ r .s2 .hi,
    z0 ≔ r .z0 .snd .fst,
    z1 ≔ r .z1 .snd .fst),
  mid ≔ (
    s0 ≔ r .s0 .mid,
    s1 ≔ r .s1 .mid,
    s2 ≔ sym (r .s2 .mid),
    z0 ≔ r .z0 .snd .snd,
    z1 ≔ r .z1 .snd .snd))

def interchange_unmap (G : Family)
  : FamMap (boundary_family (CompleteFamily G))
      (CompleteFamily (boundary_family G))
  ≔ (
  base ≔ interchange_unmap_base G,
  fibre ≔ r z ↦ (z .fst, (z .snd .fst, sym (z .snd .snd))))

def direct_interchange (n : Dim) (G : Family)
  : FamMap (CompleteFamily (boundary_n n G))
      (boundary_n n (CompleteFamily G))
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. k ↦
    map_compose (CompleteFamily (boundary_n (suc. k) G))
      (boundary_family (CompleteFamily (boundary_n k G)))
      (boundary_n (suc. k) (CompleteFamily G))
      (interchange_map (boundary_n k G))
      (map_boundary (CompleteFamily (boundary_n k G))
         (boundary_n k (CompleteFamily G)) (direct_interchange k G))]

def direct_uninterchange (n : Dim) (G : Family)
  : FamMap (boundary_n n (CompleteFamily G))
      (CompleteFamily (boundary_n n G))
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. k ↦
    map_compose (boundary_n (suc. k) (CompleteFamily G))
      (boundary_family (CompleteFamily (boundary_n k G)))
      (CompleteFamily (boundary_n (suc. k) G))
      (map_boundary (boundary_n k (CompleteFamily G))
         (CompleteFamily (boundary_n k G)) (direct_uninterchange k G))
      (interchange_unmap (boundary_n k G))]

def direct_interchange_round (n : Dim) (G : Family)
  : let U ≔ CompleteFamily (boundary_n n G) in
    let V ≔ boundary_n n (CompleteFamily G) in
    eq (FamMap U U)
      (map_compose U V U (direct_interchange n G)
         (direct_uninterchange n G)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ CompleteFamily (boundary_n k G) in
    let V ≔ boundary_n k (CompleteFamily G) in
    let W ≔ CompleteFamily (boundary_n (suc. k) G) in
    outer.ap (FamMap U U) (FamMap W W)
      (m ↦
       map_compose W (boundary_family U) W
         (interchange_map (boundary_n k G))
         (map_compose (boundary_family U) (boundary_family U) W
            (map_boundary U U m) (interchange_unmap (boundary_n k G))))
      (map_compose U V U (direct_interchange k G)
         (direct_uninterchange k G)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
      (direct_interchange_round k G)]

def direct_uninterchange_round (n : Dim) (G : Family)
  : let U ≔ CompleteFamily (boundary_n n G) in
    let V ≔ boundary_n n (CompleteFamily G) in
    eq (FamMap V V)
      (map_compose V U V (direct_uninterchange n G)
         (direct_interchange n G)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ CompleteFamily (boundary_n k G) in
    let V ≔ boundary_n k (CompleteFamily G) in
    outer.ap (FamMap V V) (FamMap (boundary_family V) (boundary_family V))
      (map_boundary V V)
      (map_compose V U V (direct_uninterchange k G)
         (direct_interchange k G)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
      (direct_uninterchange_round k G)]

def direct_fresh_boundary (n : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H) (x : Cell ((boundary_n n G) .base))
  : (boundary_n n H) .base
  ≔ (map_n n (CompleteFamily G) H m) .base (direct_interchange n G .base x)

def direct_fresh_fill (n : Dim) (G H : Family)
  (m : FamMap (CompleteFamily G) H) (f : FillAt n H)
  (x : Cell ((boundary_n n G) .base))
  : (boundary_n n H) .fibre (direct_fresh_boundary n G H m x)
  ≔ f (direct_fresh_boundary n G H m x)
