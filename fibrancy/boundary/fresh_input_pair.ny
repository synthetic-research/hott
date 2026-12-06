import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "fresh_boundary"
import "boundary_decoration"
import "parameter_selection"

{` A fresh pair of endpoints need not have a bridge between them.
Each is a complete grid in the previously prescribed directions. `}
def FreshEndpoints (G : Family) (I : G .base → Type) (x : Cell (G .base))
  : Type
  ≔ Pair (I (x .lo)) (a ↦ I (x .hi))

def pack_fresh_endpoints (n : Dim) (G : Family) (I : G .base → Type)
  (x : Cell ((boundary_n n G) .base)) (a : ParameterAt n G I (x .lo))
  (b : ParameterAt n G I (x .hi))
  : FreshParam n G (FreshEndpoints G I) x
  ≔ match n [
| zero. ↦ (a, b)
| suc. k ↦
    let h ≔ pack_fresh_endpoints k G I in
    let u ≔ interchange_base (boundary_n k G) x in
    (h (u .s0) (a .fst) (b .fst),
     (h (u .s1) (a .snd .fst) (b .snd .fst),
      rel h (u .s2) (a .snd .snd) (b .snd .snd)))]

def FreshEndpointGrids (n : Dim) (G : Family) (I : G .base → Type)
  (x : Cell ((boundary_n n G) .base))
  : Type
  ≔ Pair (ParameterAt n G I (x .lo)) (a ↦ ParameterAt n G I (x .hi))

def unpack_fresh_endpoints (n : Dim) (G : Family) (I : G .base → Type)
  (x : Cell ((boundary_n n G) .base))
  (p : FreshParam n G (FreshEndpoints G I) x)
  : FreshEndpointGrids n G I x
  ≔ match n [
| zero. ↦ p
| suc. k ↦
    let h ≔ unpack_fresh_endpoints k G I in
    let u ≔ interchange_base (boundary_n k G) x in
    let p0 ≔ h (u .s0) (p .fst) in
    let p1 ≔ h (u .s1) (p .snd .fst) in
    let p2 ≔ rel h (u .s2) (p .snd .snd) in
    ((p0 .fst, (p1 .fst, p2 .fst)), (p0 .snd, (p1 .snd, p2 .snd)))]

def pack_fresh_round (n : Dim) (G : Family) (I : G .base → Type)
  (x : Cell ((boundary_n n G) .base))
  (p : FreshParam n G (FreshEndpoints G I) x)
  : eq (FreshParam n G (FreshEndpoints G I) x)
      (pack_fresh_endpoints n G I x (unpack_fresh_endpoints n G I x p .fst)
         (unpack_fresh_endpoints n G I x p .snd)) p
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let h ≔ unpack_fresh_endpoints k G I in
    let m ≔ pack_fresh_endpoints k G I in
    let l ≔ pack_fresh_round k G I in
    let P ≔ FreshParam k G (FreshEndpoints G I) in
    let u ≔ interchange_base (boundary_n k G) x in
    let p0 ≔ h (u .s0) (p .fst) in
    let p1 ≔ h (u .s1) (p .snd .fst) in
    let p2 ≔ rel h (u .s2) (p .snd .snd) in
    packed_cell_path (P (u .s0)) (P (u .s1)) (rel P (u .s2))
      (m (u .s0) (p0 .fst) (p0 .snd)) (p .fst)
      (m (u .s1) (p1 .fst) (p1 .snd)) (p .snd .fst)
      (rel m (u .s2) (p2 .fst) (p2 .snd)) (p .snd .snd)
      (l (u .s0) (p .fst)) (l (u .s1) (p .snd .fst))
      (rel l (u .s2) (p .snd .snd))]

def unpack_fresh_round (n : Dim) (G : Family) (I : G .base → Type)
  (x : Cell ((boundary_n n G) .base)) (ab : FreshEndpointGrids n G I x)
  : eq (FreshEndpointGrids n G I x)
      (unpack_fresh_endpoints n G I x
         (pack_fresh_endpoints n G I x (ab .fst) (ab .snd))) ab
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let a ≔ ab .fst in
    let b ≔ ab .snd in
    let u ≔ interchange_base (boundary_n k G) x in
    let P ≔ ParameterAt k G I in
    let H ≔ FreshEndpointGrids k G I in
    let m ≔ pack_fresh_endpoints k G I in
    let h ≔ unpack_fresh_endpoints k G I in
    let l ≔ unpack_fresh_round k G I in
    let ab0 : H (u .s0) ≔ (a .fst, b .fst) in
    let ab1 : H (u .s1) ≔ (a .snd .fst, b .snd .fst) in
    let ab2 : rel H (u .s2) ab0 ab1 ≔ (a .snd .snd, b .snd .snd) in
    let v0 ≔ h (u .s0) (m (u .s0) (ab0 .fst) (ab0 .snd)) in
    let v1 ≔ h (u .s1) (m (u .s1) (ab1 .fst) (ab1 .snd)) in
    let v2 ≔ rel h (u .s2) (rel m (u .s2) (ab2 .fst) (ab2 .snd)) in
    let D
      ≔ Pair (H (u .s0)) (p ↦ Pair (H (u .s1)) (q ↦ rel H (u .s2) p q)) in
    let F : D → FreshEndpointGrids (suc. k) G I x ≔ v ↦ (
      (v .fst .fst, (v .snd .fst .fst, v .snd .snd .fst)),
      (v .fst .snd, (v .snd .fst .snd, v .snd .snd .snd))) in
    outer.ap D (FreshEndpointGrids (suc. k) G I x) F (v0, (v1, v2))
      (ab0, (ab1, ab2))
      (packed_cell_path (H (u .s0)) (H (u .s1)) (rel H (u .s2)) v0 ab0 v1
         ab1 v2 ab2 (l (u .s0) ab0) (l (u .s1) ab1) (rel l (u .s2) ab2))]

{` A pointwise map on the independent endpoints commutes with packing.
This is an equality of complete grids, not just their vertices. `}
def fresh_endpoint_map (G : Family) (I J : G .base → Type)
  (f : (s : G .base) → I s → J s) (x : Cell (G .base))
  (p : FreshEndpoints G I x)
  : FreshEndpoints G J x
  ≔ (f (x .lo) (p .fst), f (x .hi) (p .snd))

def pack_fresh_natural (n : Dim) (G : Family) (I J : G .base → Type)
  (f : (s : G .base) → I s → J s) (x : Cell ((boundary_n n G) .base))
  (a : ParameterAt n G I (x .lo)) (b : ParameterAt n G I (x .hi))
  : eq (FreshParam n G (FreshEndpoints G J) x)
      (param_map_n n (CompleteFamily G) (FreshEndpoints G I)
         (FreshEndpoints G J) (fresh_endpoint_map G I J f)
         (interchange_n n G .base x) (pack_fresh_endpoints n G I x a b))
      (pack_fresh_endpoints n G J x (param_map_n n G I J f (x .lo) a)
         (param_map_n n G I J f (x .hi) b))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let u ≔ interchange_base (boundary_n k G) x in
    let P ≔ FreshParam k G (FreshEndpoints G J) in
    let m
      : (x : Cell ((boundary_n k G) .base)) → ParameterAt k G I (x .lo) →
        ParameterAt k G I (x .hi)
        → P x
      ≔ x a b ↦
        param_map_n k (CompleteFamily G) (FreshEndpoints G I)
          (FreshEndpoints G J) (fresh_endpoint_map G I J f)
          (interchange_n k G .base x) (pack_fresh_endpoints k G I x a b) in
    let h
      : (x : Cell ((boundary_n k G) .base)) → ParameterAt k G I (x .lo) →
        ParameterAt k G I (x .hi)
        → P x
      ≔ x a b ↦
        pack_fresh_endpoints k G J x (param_map_n k G I J f (x .lo) a)
          (param_map_n k G I J f (x .hi) b) in
    let l ≔ pack_fresh_natural k G I J f in
    packed_cell_path (P (u .s0)) (P (u .s1)) (rel P (u .s2))
      (m (u .s0) (a .fst) (b .fst)) (h (u .s0) (a .fst) (b .fst))
      (m (u .s1) (a .snd .fst) (b .snd .fst))
      (h (u .s1) (a .snd .fst) (b .snd .fst))
      (rel m (u .s2) (a .snd .snd) (b .snd .snd))
      (rel h (u .s2) (a .snd .snd) (b .snd .snd))
      (l (u .s0) (a .fst) (b .fst)) (l (u .s1) (a .snd .fst) (b .snd .fst))
      (rel l (u .s2) (a .snd .snd) (b .snd .snd))]
