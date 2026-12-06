import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "parameter_factor"

{` Two independently prescribed witnesses on exactly the same base.
At higher depth they must share all their prescribed lower faces. `}
def FibrewiseSelfProduct (G : Family) : Family ≔ (
  base ≔ G .base,
  fibre ≔ s ↦ Pair (G .fibre s) (z ↦ G .fibre s))

def fibrewise_first (G : Family) : FamMap (FibrewiseSelfProduct G) G ≔ (
  base ≔ s ↦ s,
  fibre ≔ s z ↦ z .fst)

def fibrewise_second (G : Family) : FamMap (FibrewiseSelfProduct G) G ≔ (
  base ≔ s ↦ s,
  fibre ≔ s z ↦ z .snd)

def fibrewise_pack_boundary (G : Family)
  : FamMap (FibrewiseSelfProduct (boundary_family G))
      (boundary_family (FibrewiseSelfProduct G))
  ≔ (
  base ≔ r ↦ (
    s0 ≔ r .s0,
    s1 ≔ r .s1,
    s2 ≔ r .s2,
    z0 ≔ (r .z0, r .z0),
    z1 ≔ (r .z1, r .z1)),
  fibre ≔ r z ↦ (z .fst, z .snd))

def fibrewise_pack_n (n : Dim) (G : Family)
  : FamMap (FibrewiseSelfProduct (boundary_n n G))
      (boundary_n n (FibrewiseSelfProduct G))
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ FibrewiseSelfProduct U in
    let V ≔ boundary_n k (FibrewiseSelfProduct G) in
    map_compose (FibrewiseSelfProduct (boundary_family U))
      (boundary_family W) (boundary_family V) (fibrewise_pack_boundary U)
      (map_boundary W V (fibrewise_pack_n k G))]

{` Both complete cells are recovered, including the common prescribed
boundary state. These laws are outer equality of maps at variable n. `}
def fibrewise_first_n (n : Dim) (G : Family)
  : eq (FamMap (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n G))
      (map_compose (FibrewiseSelfProduct (boundary_n n G))
         (boundary_n n (FibrewiseSelfProduct G)) (boundary_n n G)
         (fibrewise_pack_n n G)
         (map_n n (FibrewiseSelfProduct G) G (fibrewise_first G)))
      (fibrewise_first (boundary_n n G))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ FibrewiseSelfProduct U in
    let V ≔ boundary_n k (FibrewiseSelfProduct G) in
    let J ≔ FibrewiseSelfProduct (boundary_family U) in
    outer.ap (FamMap W U) (FamMap J (boundary_family U))
      (m ↦
       map_compose J (boundary_family W) (boundary_family U)
         (fibrewise_pack_boundary U) (map_boundary W U m))
      (map_compose W V U (fibrewise_pack_n k G)
         (map_n k (FibrewiseSelfProduct G) G (fibrewise_first G)))
      (fibrewise_first U) (fibrewise_first_n k G)]

def fibrewise_second_n (n : Dim) (G : Family)
  : eq (FamMap (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n G))
      (map_compose (FibrewiseSelfProduct (boundary_n n G))
         (boundary_n n (FibrewiseSelfProduct G)) (boundary_n n G)
         (fibrewise_pack_n n G)
         (map_n n (FibrewiseSelfProduct G) G (fibrewise_second G)))
      (fibrewise_second (boundary_n n G))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ FibrewiseSelfProduct U in
    let V ≔ boundary_n k (FibrewiseSelfProduct G) in
    let J ≔ FibrewiseSelfProduct (boundary_family U) in
    outer.ap (FamMap W U) (FamMap J (boundary_family U))
      (m ↦
       map_compose J (boundary_family W) (boundary_family U)
         (fibrewise_pack_boundary U) (map_boundary W U m))
      (map_compose W V U (fibrewise_pack_n k G)
         (map_n k (FibrewiseSelfProduct G) G (fibrewise_second G)))
      (fibrewise_second U) (fibrewise_second_n k G)]

{` A map on pairs with a projection law can be applied to the two
actual independently supplied witnesses at arbitrary depth. `}
def fibrewise_apply_n (n : Dim) (G H : Family)
  (p : FamMap (FibrewiseSelfProduct G) H)
  : FamMap (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n H)
  ≔ map_compose (FibrewiseSelfProduct (boundary_n n G))
      (boundary_n n (FibrewiseSelfProduct G)) (boundary_n n H)
      (fibrewise_pack_n n G) (map_n n (FibrewiseSelfProduct G) H p)

def fibrewise_apply_projection_n (n : Dim) (G H K : Family)
  (p : FamMap (FibrewiseSelfProduct G) H) (q : FamMap H K)
  (t : FamMap (FibrewiseSelfProduct G) K)
  (h : eq (FamMap (FibrewiseSelfProduct G) K)
         (map_compose (FibrewiseSelfProduct G) H K p q) t)
  : eq (FamMap (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n K))
      (map_compose (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n H)
         (boundary_n n K) (fibrewise_apply_n n G H p) (map_n n H K q))
      (fibrewise_apply_n n G K t)
  ≔ match n [
| zero. ↦ h
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ FibrewiseSelfProduct U in
    let J ≔ FibrewiseSelfProduct (boundary_family U) in
    let V ≔ boundary_n k H in
    let Z ≔ boundary_n k K in
    outer.ap (FamMap W Z) (FamMap J (boundary_family Z))
      (m ↦
       map_compose J (boundary_family W) (boundary_family Z)
         (fibrewise_pack_boundary U) (map_boundary W Z m))
      (map_compose W V Z (fibrewise_apply_n k G H p) (map_n k H K q))
      (fibrewise_apply_n k G K t)
      (fibrewise_apply_projection_n k G H K p q t h)]

{` The two projected values of a paired action are exact at the
original common boundary, not the image of a replacement boundary. `}
def fibrewise_apply_first_n (n : Dim) (G H K : Family)
  (p : FamMap (FibrewiseSelfProduct G) H) (q : FamMap H K) (m : FamMap G K)
  (h : eq (FamMap (FibrewiseSelfProduct G) K)
         (map_compose (FibrewiseSelfProduct G) H K p q)
         (map_compose (FibrewiseSelfProduct G) G K (fibrewise_first G) m))
  : eq (FamMap (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n K))
      (map_compose (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n H)
         (boundary_n n K) (fibrewise_apply_n n G H p) (map_n n H K q))
      (map_compose (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n G)
         (boundary_n n K) (fibrewise_first (boundary_n n G))
         (map_n n G K m))
  ≔ match n [
| zero. ↦ h
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ FibrewiseSelfProduct U in
    let J ≔ FibrewiseSelfProduct (boundary_family U) in
    let V ≔ boundary_n k H in
    let Z ≔ boundary_n k K in
    outer.ap (FamMap W Z) (FamMap J (boundary_family Z))
      (m ↦
       map_compose J (boundary_family W) (boundary_family Z)
         (fibrewise_pack_boundary U) (map_boundary W Z m))
      (map_compose W V Z (fibrewise_apply_n k G H p) (map_n k H K q))
      (map_compose W U Z (fibrewise_first U) (map_n k G K m))
      (fibrewise_apply_first_n k G H K p q m h)]

{` The two projected values of a paired action are exact at the
original common boundary, not the image of a replacement boundary. `}
def fibrewise_apply_second_n (n : Dim) (G H K : Family)
  (p : FamMap (FibrewiseSelfProduct G) H) (q : FamMap H K) (m : FamMap G K)
  (h : eq (FamMap (FibrewiseSelfProduct G) K)
         (map_compose (FibrewiseSelfProduct G) H K p q)
         (map_compose (FibrewiseSelfProduct G) G K (fibrewise_second G) m))
  : eq (FamMap (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n K))
      (map_compose (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n H)
         (boundary_n n K) (fibrewise_apply_n n G H p) (map_n n H K q))
      (map_compose (FibrewiseSelfProduct (boundary_n n G)) (boundary_n n G)
         (boundary_n n K) (fibrewise_second (boundary_n n G))
         (map_n n G K m))
  ≔ match n [
| zero. ↦ h
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ FibrewiseSelfProduct U in
    let J ≔ FibrewiseSelfProduct (boundary_family U) in
    let V ≔ boundary_n k H in
    let Z ≔ boundary_n k K in
    outer.ap (FamMap W Z) (FamMap J (boundary_family Z))
      (m ↦
       map_compose J (boundary_family W) (boundary_family Z)
         (fibrewise_pack_boundary U) (map_boundary W Z m))
      (map_compose W V Z (fibrewise_apply_n k G H p) (map_n k H K q))
      (map_compose W U Z (fibrewise_second U) (map_n k G K m))
      (fibrewise_apply_second_n k G H K p q m h)]

{` The diagonal on a shared boundary duplicates every prescribed
witness; the paired action agrees with its actual higher action. `}
def fibrewise_diagonal (G : Family) : FamMap G (FibrewiseSelfProduct G) ≔ (
  base ≔ s ↦ s,
  fibre ≔ s z ↦ (z, z))

def fibrewise_apply_diagonal_n (n : Dim) (G H : Family)
  (p : FamMap (FibrewiseSelfProduct G) H)
  : eq (FamMap (boundary_n n G) (boundary_n n H))
      (map_compose (boundary_n n G) (FibrewiseSelfProduct (boundary_n n G))
         (boundary_n n H) (fibrewise_diagonal (boundary_n n G))
         (fibrewise_apply_n n G H p))
      (map_n n G H
         (map_compose G (FibrewiseSelfProduct G) H (fibrewise_diagonal G) p))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ FibrewiseSelfProduct U in
    let V ≔ boundary_n k H in
    outer.ap (FamMap U V) (FamMap (boundary_family U) (boundary_family V))
      (map_boundary U V)
      (map_compose U W V (fibrewise_diagonal U) (fibrewise_apply_n k G H p))
      (map_n k G H
         (map_compose G (FibrewiseSelfProduct G) H (fibrewise_diagonal G) p))
      (fibrewise_apply_diagonal_n k G H p)]
