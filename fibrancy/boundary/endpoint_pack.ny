import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "parameter_factor"
import "product_boundary"

{` Decorate a boundary state with a replacement value over its image.
The old fibre remains the actual original witness. `}
def ReplacementFamily (G H : Family) (m : FamMap G H) : Family ≔ (
  base ≔ Pair (G .base) (s ↦ H .fibre (m .base s)),
  fibre ≔ s ↦ G .fibre (s .fst))

def replacement_old (G H : Family) (m : FamMap G H)
  : FamMap (ReplacementFamily G H m) G
  ≔ (base ≔ s ↦ s .fst, fibre ≔ s z ↦ z)

def replacement_new (G H : Family) (m : FamMap G H)
  : FamMap (ReplacementFamily G H m) H
  ≔ (base ≔ s ↦ m .base (s .fst), fibre ≔ s z ↦ s .snd)

{` Both prescribed faces use their old image values. Only the new
interior value is supplied independently. `}
def replacement_boundary (G H : Family) (m : FamMap G H)
  : FamMap
      (ReplacementFamily (boundary_family G) (boundary_family H)
         (map_boundary G H m)) (boundary_family (ReplacementFamily G H m))
  ≔ (
  base ≔ s ↦ (
    s0 ≔ (s .fst .s0, m .fibre (s .fst .s0) (s .fst .z0)),
    s1 ≔ (s .fst .s1, m .fibre (s .fst .s1) (s .fst .z1)),
    s2 ≔ (s .fst .s2, s .snd),
    z0 ≔ s .fst .z0,
    z1 ≔ s .fst .z1),
  fibre ≔ s z ↦ z)

def replacement_boundary_old (G H : Family) (m : FamMap G H)
  : eq
      (FamMap
         (ReplacementFamily (boundary_family G) (boundary_family H)
            (map_boundary G H m)) (boundary_family G))
      (map_compose
         (ReplacementFamily (boundary_family G) (boundary_family H)
            (map_boundary G H m))
         (boundary_family (ReplacementFamily G H m)) (boundary_family G)
         (replacement_boundary G H m)
         (map_boundary (ReplacementFamily G H m) G (replacement_old G H m)))
      (replacement_old (boundary_family G) (boundary_family H)
         (map_boundary G H m))
  ≔ rfl.

def replacement_boundary_new (G H : Family) (m : FamMap G H)
  : eq
      (FamMap
         (ReplacementFamily (boundary_family G) (boundary_family H)
            (map_boundary G H m)) (boundary_family H))
      (map_compose
         (ReplacementFamily (boundary_family G) (boundary_family H)
            (map_boundary G H m))
         (boundary_family (ReplacementFamily G H m)) (boundary_family H)
         (replacement_boundary G H m)
         (map_boundary (ReplacementFamily G H m) H (replacement_new G H m)))
      (replacement_new (boundary_family G) (boundary_family H)
         (map_boundary G H m))
  ≔ rfl.

def ReplacementAt (n : Dim) (G H : Family) (m : FamMap G H) : Family
  ≔ ReplacementFamily (boundary_n n G) (boundary_n n H) (map_n n G H m)

def replacement_pack_n (n : Dim) (G H : Family) (m : FamMap G H)
  : FamMap (ReplacementAt n G H m) (boundary_n n (ReplacementFamily G H m))
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k H in
    let W ≔ ReplacementAt k G H m in
    let K ≔ boundary_n k (ReplacementFamily G H m) in
    map_compose (ReplacementAt (suc. k) G H m) (boundary_family W)
      (boundary_family K) (replacement_boundary U V (map_n k G H m))
      (map_boundary W K (replacement_pack_n k G H m))]

{` These are equalities of whole family maps, including prescribed
boundary values, not just pointwise equalities of interior values. `}
def replacement_pack_old_n (n : Dim) (G H : Family) (m : FamMap G H)
  : eq (FamMap (ReplacementAt n G H m) (boundary_n n G))
      (map_compose (ReplacementAt n G H m)
         (boundary_n n (ReplacementFamily G H m)) (boundary_n n G)
         (replacement_pack_n n G H m)
         (map_n n (ReplacementFamily G H m) G (replacement_old G H m)))
      (replacement_old (boundary_n n G) (boundary_n n H) (map_n n G H m))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k H in
    let W ≔ ReplacementAt k G H m in
    let K ≔ boundary_n k (ReplacementFamily G H m) in
    let J ≔ ReplacementAt (suc. k) G H m in
    let b ≔ replacement_boundary U V (map_n k G H m) in
    outer.ap (FamMap W U) (FamMap J (boundary_family U))
      (h ↦
       map_compose J (boundary_family W) (boundary_family U) b
         (map_boundary W U h))
      (map_compose W K U (replacement_pack_n k G H m)
         (map_n k (ReplacementFamily G H m) G (replacement_old G H m)))
      (replacement_old U V (map_n k G H m))
      (replacement_pack_old_n k G H m)]

def replacement_pack_new_n (n : Dim) (G H : Family) (m : FamMap G H)
  : eq (FamMap (ReplacementAt n G H m) (boundary_n n H))
      (map_compose (ReplacementAt n G H m)
         (boundary_n n (ReplacementFamily G H m)) (boundary_n n H)
         (replacement_pack_n n G H m)
         (map_n n (ReplacementFamily G H m) H (replacement_new G H m)))
      (replacement_new (boundary_n n G) (boundary_n n H) (map_n n G H m))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k H in
    let W ≔ ReplacementAt k G H m in
    let K ≔ boundary_n k (ReplacementFamily G H m) in
    let J ≔ ReplacementAt (suc. k) G H m in
    let b ≔ replacement_boundary U V (map_n k G H m) in
    outer.ap (FamMap W V) (FamMap J (boundary_family V))
      (h ↦
       map_compose J (boundary_family W) (boundary_family V) b
         (map_boundary W V h))
      (map_compose W K V (replacement_pack_n k G H m)
         (map_n k (ReplacementFamily G H m) H (replacement_new G H m)))
      (replacement_new U V (map_n k G H m))
      (replacement_pack_new_n k G H m)]

{` Apply a given replacement algorithm to the packed data. Its output
boundary is the image of the packed data, not an independently
prescribed boundary. `}
def replacement_apply_n (n : Dim) (G H K : Family) (m : FamMap G H)
  (p : FamMap (ReplacementFamily G H m) K)
  : FamMap (ReplacementAt n G H m) (boundary_n n K)
  ≔ map_compose (ReplacementAt n G H m)
      (boundary_n n (ReplacementFamily G H m)) (boundary_n n K)
      (replacement_pack_n n G H m) (map_n n (ReplacementFamily G H m) K p)

{` A projection law of the algorithm extends to the complete packed
family map by induction on internal dimension. `}
def replacement_apply_projection_n (n : Dim) (G H K L : Family)
  (m : FamMap G H) (p : FamMap (ReplacementFamily G H m) K)
  (q : FamMap K L) (t : FamMap (ReplacementFamily G H m) L)
  (h : eq (FamMap (ReplacementFamily G H m) L)
         (map_compose (ReplacementFamily G H m) K L p q) t)
  : eq (FamMap (ReplacementAt n G H m) (boundary_n n L))
      (map_compose (ReplacementAt n G H m) (boundary_n n K)
         (boundary_n n L) (replacement_apply_n n G H K m p) (map_n n K L q))
      (replacement_apply_n n G H L m t)
  ≔ match n [
| zero. ↦ h
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k H in
    let W ≔ ReplacementAt k G H m in
    let J ≔ ReplacementAt (suc. k) G H m in
    let Y ≔ boundary_n k K in
    let Z ≔ boundary_n k L in
    let b ≔ replacement_boundary U V (map_n k G H m) in
    outer.ap (FamMap W Z) (FamMap J (boundary_family Z))
      (v ↦
       map_compose J (boundary_family W) (boundary_family Z) b
         (map_boundary W Z v))
      (map_compose W Y Z (replacement_apply_n k G H K m p) (map_n k K L q))
      (replacement_apply_n k G H L m t)
      (replacement_apply_projection_n k G H K L m p q t h)]

{` The image under m is the independently supplied complete new
value, at exactly the old projected boundary. `}
def replacement_apply_new_n (n : Dim) (G H : Family) (m : FamMap G H)
  (p : FamMap (ReplacementFamily G H m) G)
  (h : eq (FamMap (ReplacementFamily G H m) H)
         (map_compose (ReplacementFamily G H m) G H p m)
         (replacement_new G H m))
  : eq (FamMap (ReplacementAt n G H m) (boundary_n n H))
      (map_compose (ReplacementAt n G H m) (boundary_n n G)
         (boundary_n n H) (replacement_apply_n n G H G m p) (map_n n G H m))
      (replacement_new (boundary_n n G) (boundary_n n H) (map_n n G H m))
  ≔
  let W ≔ ReplacementAt n G H m in
  let U ≔ boundary_n n G in
  let V ≔ boundary_n n H in
  let x
    ≔ map_compose W U V (replacement_apply_n n G H G m p) (map_n n G H m)
    in
  let y ≔ replacement_apply_n n G H H m (replacement_new G H m) in
  let z ≔ replacement_new U V (map_n n G H m) in
  eq.cat (FamMap W V) x y z
    (replacement_apply_projection_n n G H G H m p m (replacement_new G H m)
       h) (replacement_pack_new_n n G H m)

{` A projection left unchanged by the replacement algorithm remains
unchanged relative to the original complete witness at every depth. `}
def replacement_apply_preserves_n (n : Dim) (G H L : Family)
  (m : FamMap G H) (p : FamMap (ReplacementFamily G H m) G)
  (q : FamMap G L)
  (h : eq (FamMap (ReplacementFamily G H m) L)
         (map_compose (ReplacementFamily G H m) G L p q)
         (map_compose (ReplacementFamily G H m) G L (replacement_old G H m)
            q))
  : eq (FamMap (ReplacementAt n G H m) (boundary_n n L))
      (map_compose (ReplacementAt n G H m) (boundary_n n G)
         (boundary_n n L) (replacement_apply_n n G H G m p) (map_n n G L q))
      (map_compose (ReplacementAt n G H m) (boundary_n n G)
         (boundary_n n L)
         (replacement_old (boundary_n n G) (boundary_n n H) (map_n n G H m))
         (map_n n G L q))
  ≔
  let D ≔ ReplacementFamily G H m in
  let W ≔ ReplacementAt n G H m in
  let U ≔ boundary_n n G in
  let V ≔ boundary_n n H in
  let Z ≔ boundary_n n L in
  let T ≔ FamMap W Z in
  let o ≔ replacement_old G H m in
  let t ≔ map_compose D G L o q in
  let a
    ≔ map_compose W U Z (replacement_apply_n n G H G m p) (map_n n G L q)
    in
  let b ≔ replacement_apply_n n G H L m t in
  let c
    ≔ map_compose W U Z (replacement_apply_n n G H G m o) (map_n n G L q)
    in
  let d
    ≔ map_compose W U Z (replacement_old U V (map_n n G H m))
        (map_n n G L q) in
  eq.cat T a b d (replacement_apply_projection_n n G H G L m p q t h)
    (eq.cat T b c d
       (eq.inv T c b
          (replacement_apply_projection_n n G H G L m o q t rfl.))
       (outer.ap (FamMap W U) T (v ↦ map_compose W U Z v (map_n n G L q))
          (replacement_apply_n n G H G m o)
          (replacement_old U V (map_n n G H m))
          (replacement_pack_old_n n G H m)))

{` The two endpoints of the distinguished comparison axis. The
replacement is a complete pair of witnesses at the projected state. `}
def endpoint_pair (G : Family)
  : FamMap (boundary_family G) (ProductFamily G G)
  ≔ (base ≔ r ↦ (r .s0, r .s1), fibre ≔ r w ↦ (r .z0, r .z1))

def EndpointReplacement (G : Family) : Family
  ≔ ReplacementFamily (boundary_family G) (ProductFamily G G)
      (endpoint_pair G)

def EndpointReplacementAt (n : Dim) (G : Family) : Family
  ≔ ReplacementAt n (boundary_family G) (ProductFamily G G)
      (endpoint_pair G)

def endpoint_pack_n (n : Dim) (G : Family)
  : FamMap (EndpointReplacementAt n G)
      (boundary_n n (EndpointReplacement G))
  ≔ replacement_pack_n n (boundary_family G) (ProductFamily G G)
      (endpoint_pair G)

{` Explicit bridge-depth check: all old boundary faces are retained,
and only the replacement endpoint bridges are supplied afresh. `}
def endpoint_pack_bridge (G : Family)
  (r : BoundaryBase (boundary_family G))
  (v : BoundaryFibre (ProductFamily G G)
         ((map_boundary (boundary_family G) (ProductFamily G G)
             (endpoint_pair G)) .base r))
  : eq (BoundaryBase (EndpointReplacement G))
      (endpoint_pack_n (suc. zero.) G .base (r, v))
      (s0 ≔ (r .s0, (r .s0 .z0, r .s0 .z1)),
       s1 ≔ (r .s1, (r .s1 .z0, r .s1 .z1)),
       s2 ≔ (r .s2, v),
       z0 ≔ r .z0,
       z1 ≔ r .z1)
  ≔ rfl.

