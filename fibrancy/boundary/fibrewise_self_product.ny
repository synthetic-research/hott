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
def TwinFamily (G : Family) : Family ≔ (
  base ≔ G .base,
  fibre ≔ s ↦ Pair (G .fibre s) (z ↦ G .fibre s))

def twin_first (G : Family) : FamMap (TwinFamily G) G ≔ (
  base ≔ s ↦ s,
  fibre ≔ s z ↦ z .fst)

def twin_second (G : Family) : FamMap (TwinFamily G) G ≔ (
  base ≔ s ↦ s,
  fibre ≔ s z ↦ z .snd)

def twin_pack_boundary (G : Family)
  : FamMap (TwinFamily (boundary_family G))
      (boundary_family (TwinFamily G))
  ≔ (
  base ≔ r ↦ (
    s0 ≔ r .s0,
    s1 ≔ r .s1,
    s2 ≔ r .s2,
    z0 ≔ (r .z0, r .z0),
    z1 ≔ (r .z1, r .z1)),
  fibre ≔ r z ↦ (z .fst, z .snd))

def twin_pack_n (n : Dim) (G : Family)
  : FamMap (TwinFamily (boundary_n n G)) (boundary_n n (TwinFamily G))
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ TwinFamily U in
    let V ≔ boundary_n k (TwinFamily G) in
    map_compose (TwinFamily (boundary_family U)) (boundary_family W)
      (boundary_family V) (twin_pack_boundary U)
      (map_boundary W V (twin_pack_n k G))]

{` Both complete cells are recovered, including the common prescribed
boundary state. These laws are outer equality of maps at variable n. `}
def twin_first_n (n : Dim) (G : Family)
  : eq (FamMap (TwinFamily (boundary_n n G)) (boundary_n n G))
      (map_compose (TwinFamily (boundary_n n G))
         (boundary_n n (TwinFamily G)) (boundary_n n G) (twin_pack_n n G)
         (map_n n (TwinFamily G) G (twin_first G)))
      (twin_first (boundary_n n G))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ TwinFamily U in
    let V ≔ boundary_n k (TwinFamily G) in
    let J ≔ TwinFamily (boundary_family U) in
    outer.ap (FamMap W U) (FamMap J (boundary_family U))
      (m ↦
       map_compose J (boundary_family W) (boundary_family U)
         (twin_pack_boundary U) (map_boundary W U m))
      (map_compose W V U (twin_pack_n k G)
         (map_n k (TwinFamily G) G (twin_first G))) (twin_first U)
      (twin_first_n k G)]

def twin_second_n (n : Dim) (G : Family)
  : eq (FamMap (TwinFamily (boundary_n n G)) (boundary_n n G))
      (map_compose (TwinFamily (boundary_n n G))
         (boundary_n n (TwinFamily G)) (boundary_n n G) (twin_pack_n n G)
         (map_n n (TwinFamily G) G (twin_second G)))
      (twin_second (boundary_n n G))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ TwinFamily U in
    let V ≔ boundary_n k (TwinFamily G) in
    let J ≔ TwinFamily (boundary_family U) in
    outer.ap (FamMap W U) (FamMap J (boundary_family U))
      (m ↦
       map_compose J (boundary_family W) (boundary_family U)
         (twin_pack_boundary U) (map_boundary W U m))
      (map_compose W V U (twin_pack_n k G)
         (map_n k (TwinFamily G) G (twin_second G))) (twin_second U)
      (twin_second_n k G)]

{` A map on pairs with a projection law can be applied to the two
actual independently supplied witnesses at arbitrary depth. `}
def twin_apply_n (n : Dim) (G H : Family) (p : FamMap (TwinFamily G) H)
  : FamMap (TwinFamily (boundary_n n G)) (boundary_n n H)
  ≔ map_compose (TwinFamily (boundary_n n G)) (boundary_n n (TwinFamily G))
      (boundary_n n H) (twin_pack_n n G) (map_n n (TwinFamily G) H p)

def twin_apply_projection_n (n : Dim) (G H K : Family)
  (p : FamMap (TwinFamily G) H) (q : FamMap H K)
  (t : FamMap (TwinFamily G) K)
  (h : eq (FamMap (TwinFamily G) K) (map_compose (TwinFamily G) H K p q) t)
  : eq (FamMap (TwinFamily (boundary_n n G)) (boundary_n n K))
      (map_compose (TwinFamily (boundary_n n G)) (boundary_n n H)
         (boundary_n n K) (twin_apply_n n G H p) (map_n n H K q))
      (twin_apply_n n G K t)
  ≔ match n [
| zero. ↦ h
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ TwinFamily U in
    let J ≔ TwinFamily (boundary_family U) in
    let V ≔ boundary_n k H in
    let Z ≔ boundary_n k K in
    outer.ap (FamMap W Z) (FamMap J (boundary_family Z))
      (m ↦
       map_compose J (boundary_family W) (boundary_family Z)
         (twin_pack_boundary U) (map_boundary W Z m))
      (map_compose W V Z (twin_apply_n k G H p) (map_n k H K q))
      (twin_apply_n k G K t) (twin_apply_projection_n k G H K p q t h)]

{` The two projected values of a paired action are exact at the
original common boundary, not the image of a replacement boundary. `}
def twin_apply_first_n (n : Dim) (G H K : Family)
  (p : FamMap (TwinFamily G) H) (q : FamMap H K) (m : FamMap G K)
  (h : eq (FamMap (TwinFamily G) K) (map_compose (TwinFamily G) H K p q)
         (map_compose (TwinFamily G) G K (twin_first G) m))
  : eq (FamMap (TwinFamily (boundary_n n G)) (boundary_n n K))
      (map_compose (TwinFamily (boundary_n n G)) (boundary_n n H)
         (boundary_n n K) (twin_apply_n n G H p) (map_n n H K q))
      (map_compose (TwinFamily (boundary_n n G)) (boundary_n n G)
         (boundary_n n K) (twin_first (boundary_n n G)) (map_n n G K m))
  ≔ match n [
| zero. ↦ h
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ TwinFamily U in
    let J ≔ TwinFamily (boundary_family U) in
    let V ≔ boundary_n k H in
    let Z ≔ boundary_n k K in
    outer.ap (FamMap W Z) (FamMap J (boundary_family Z))
      (m ↦
       map_compose J (boundary_family W) (boundary_family Z)
         (twin_pack_boundary U) (map_boundary W Z m))
      (map_compose W V Z (twin_apply_n k G H p) (map_n k H K q))
      (map_compose W U Z (twin_first U) (map_n k G K m))
      (twin_apply_first_n k G H K p q m h)]

{` The two projected values of a paired action are exact at the
original common boundary, not the image of a replacement boundary. `}
def twin_apply_second_n (n : Dim) (G H K : Family)
  (p : FamMap (TwinFamily G) H) (q : FamMap H K) (m : FamMap G K)
  (h : eq (FamMap (TwinFamily G) K) (map_compose (TwinFamily G) H K p q)
         (map_compose (TwinFamily G) G K (twin_second G) m))
  : eq (FamMap (TwinFamily (boundary_n n G)) (boundary_n n K))
      (map_compose (TwinFamily (boundary_n n G)) (boundary_n n H)
         (boundary_n n K) (twin_apply_n n G H p) (map_n n H K q))
      (map_compose (TwinFamily (boundary_n n G)) (boundary_n n G)
         (boundary_n n K) (twin_second (boundary_n n G)) (map_n n G K m))
  ≔ match n [
| zero. ↦ h
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ TwinFamily U in
    let J ≔ TwinFamily (boundary_family U) in
    let V ≔ boundary_n k H in
    let Z ≔ boundary_n k K in
    outer.ap (FamMap W Z) (FamMap J (boundary_family Z))
      (m ↦
       map_compose J (boundary_family W) (boundary_family Z)
         (twin_pack_boundary U) (map_boundary W Z m))
      (map_compose W V Z (twin_apply_n k G H p) (map_n k H K q))
      (map_compose W U Z (twin_second U) (map_n k G K m))
      (twin_apply_second_n k G H K p q m h)]

{` The diagonal on a shared boundary duplicates every prescribed
witness; the paired action agrees with its actual higher action. `}
def twin_diagonal (G : Family) : FamMap G (TwinFamily G) ≔ (
  base ≔ s ↦ s,
  fibre ≔ s z ↦ (z, z))

def twin_apply_diagonal_n (n : Dim) (G H : Family)
  (p : FamMap (TwinFamily G) H)
  : eq (FamMap (boundary_n n G) (boundary_n n H))
      (map_compose (boundary_n n G) (TwinFamily (boundary_n n G))
         (boundary_n n H) (twin_diagonal (boundary_n n G))
         (twin_apply_n n G H p))
      (map_n n G H (map_compose G (TwinFamily G) H (twin_diagonal G) p))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let W ≔ TwinFamily U in
    let V ≔ boundary_n k H in
    outer.ap (FamMap U V) (FamMap (boundary_family U) (boundary_family V))
      (map_boundary U V)
      (map_compose U W V (twin_diagonal U) (twin_apply_n k G H p))
      (map_n k G H (map_compose G (TwinFamily G) H (twin_diagonal G) p))
      (twin_apply_diagonal_n k G H p)]
