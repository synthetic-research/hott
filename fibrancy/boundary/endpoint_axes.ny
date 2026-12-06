import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "boundary_axes"
import "parameter_factor"
import "product_boundary"
import "endpoint_pack"

{` Unlike a mere rearrangement of a dimension index, these maps
exchange all prescribed states and witnesses and the interior. `}
def endpoint_exchange (G : Family)
  : FamMap (boundary_family (boundary_family G))
      (boundary_family (boundary_family G))
  ≔ (base ≔ swap_boundary_base G, fibre ≔ r z ↦ sym z)

def endpoint_axis_in (n : Dim) (G : Family)
  : FamMap (boundary_family (boundary_n n G))
      (boundary_n n (boundary_family G))
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k (boundary_family G) in
    map_compose (boundary_family (boundary_family U))
      (boundary_family (boundary_family U)) (boundary_family V)
      (endpoint_exchange U)
      (map_boundary (boundary_family U) V (endpoint_axis_in k G))]

def endpoint_axis_out (n : Dim) (G : Family)
  : FamMap (boundary_n n (boundary_family G))
      (boundary_family (boundary_n n G))
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k (boundary_family G) in
    map_compose (boundary_family V) (boundary_family (boundary_family U))
      (boundary_family (boundary_family U))
      (map_boundary V (boundary_family U) (endpoint_axis_out k G))
      (endpoint_exchange U)]

def endpoint_axis_round (n : Dim) (G : Family)
  : let U ≔ boundary_family (boundary_n n G) in
    let V ≔ boundary_n n (boundary_family G) in
    eq (FamMap U U)
      (map_compose U V U (endpoint_axis_in n G) (endpoint_axis_out n G))
      (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k (boundary_family G) in
    let W ≔ boundary_family U in
    let X ≔ boundary_family W in
    let e ≔ endpoint_exchange U in
    outer.ap (FamMap W W) (FamMap X X)
      (m ↦ map_compose X X X e (map_compose X X X (map_boundary W W m) e))
      (map_compose W V W (endpoint_axis_in k G) (endpoint_axis_out k G))
      (base ≔ s ↦ s, fibre ≔ s z ↦ z) (endpoint_axis_round k G)]

def endpoint_axis_round_back (n : Dim) (G : Family)
  : let U ≔ boundary_family (boundary_n n G) in
    let V ≔ boundary_n n (boundary_family G) in
    eq (FamMap V V)
      (map_compose V U V (endpoint_axis_out n G) (endpoint_axis_in n G))
      (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_family (boundary_n k G) in
    let V ≔ boundary_n k (boundary_family G) in
    outer.ap (FamMap V V) (FamMap (boundary_family V) (boundary_family V))
      (map_boundary V V)
      (map_compose V U V (endpoint_axis_out k G) (endpoint_axis_in k G))
      (base ≔ s ↦ s, fibre ≔ s z ↦ z) (endpoint_axis_round_back k G)]

{` Pack the two separate endpoint cells as one product cell. `}
def endpoint_product_pack (G H : Family)
  : FamMap (ProductFamily (boundary_family G) (boundary_family H))
      (boundary_family (ProductFamily G H))
  ≔ (
  base ≔ r ↦ (
    s0 ≔ (r .fst .s0, r .snd .s0),
    s1 ≔ (r .fst .s1, r .snd .s1),
    s2 ≔ (r .fst .s2, r .snd .s2),
    z0 ≔ (r .fst .z0, r .snd .z0),
    z1 ≔ (r .fst .z1, r .snd .z1)),
  fibre ≔ r z ↦ (z .fst, z .snd))

def endpoint_product_n (n : Dim) (G H : Family)
  : FamMap (ProductFamily (boundary_n n G) (boundary_n n H))
      (boundary_n n (ProductFamily G H))
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k H in
    let W ≔ ProductFamily U V in
    let X ≔ boundary_n k (ProductFamily G H) in
    map_compose (ProductFamily (boundary_family U) (boundary_family V))
      (boundary_family W) (boundary_family X) (endpoint_product_pack U V)
      (map_boundary W X (endpoint_product_n k G H))]

def endpoint_exchange_projection (G : Family)
  : eq
      (FamMap (boundary_family (boundary_family G))
         (boundary_family (ProductFamily G G)))
      (map_compose (boundary_family (boundary_family G))
         (boundary_family (boundary_family G))
         (boundary_family (ProductFamily G G)) (endpoint_exchange G)
         (map_boundary (boundary_family G) (ProductFamily G G)
            (endpoint_pair G)))
      (map_compose (boundary_family (boundary_family G))
         (ProductFamily (boundary_family G) (boundary_family G))
         (boundary_family (ProductFamily G G))
         (endpoint_pair (boundary_family G)) (endpoint_product_pack G G))
  ≔ rfl.

{` The distinguished endpoint projection really is the original
outermost pair of cells, including all lower prescribed data. `}
def endpoint_axis_values (n : Dim) (G : Family)
  : let U ≔ boundary_n n G in
    let V ≔ boundary_n n (boundary_family G) in
    let W ≔ boundary_n n (ProductFamily G G) in
    eq (FamMap (boundary_family U) W)
      (map_compose (boundary_family U) V W (endpoint_axis_in n G)
         (map_n n (boundary_family G) (ProductFamily G G) (endpoint_pair G)))
      (map_compose (boundary_family U) (ProductFamily U U) W
         (endpoint_pair U) (endpoint_product_n n G G))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k (boundary_family G) in
    let W ≔ boundary_n k (ProductFamily G G) in
    let X ≔ boundary_family (boundary_family U) in
    outer.ap (FamMap (boundary_family U) W) (FamMap X (boundary_family W))
      (m ↦
       map_compose X X (boundary_family W) (endpoint_exchange U)
         (map_boundary (boundary_family U) W m))
      (map_compose (boundary_family U) V W (endpoint_axis_in k G)
         (map_n k (boundary_family G) (ProductFamily G G) (endpoint_pair G)))
      (map_compose (boundary_family U) (ProductFamily U U) W
         (endpoint_pair U) (endpoint_product_n k G G))
      (endpoint_axis_values k G)]

{` Unpack a product of complete boundary cells, retaining each actual
fibre value. `}
def endpoint_product_unpack (G H : Family)
  : FamMap (boundary_family (ProductFamily G H))
      (ProductFamily (boundary_family G) (boundary_family H))
  ≔ (base ≔ product_boundary_base G H, fibre ≔ r z ↦ (z .fst, z .snd))

def endpoint_product_out_n (n : Dim) (G H : Family)
  : FamMap (boundary_n n (ProductFamily G H))
      (ProductFamily (boundary_n n G) (boundary_n n H))
  ≔ match n [
| zero. ↦ (base ≔ s ↦ s, fibre ≔ s z ↦ z)
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k H in
    let W ≔ ProductFamily U V in
    let X ≔ boundary_n k (ProductFamily G H) in
    map_compose (boundary_family X) (boundary_family W)
      (ProductFamily (boundary_family U) (boundary_family V))
      (map_boundary X W (endpoint_product_out_n k G H))
      (endpoint_product_unpack U V)]

def endpoint_product_round (n : Dim) (G H : Family)
  : let U ≔ ProductFamily (boundary_n n G) (boundary_n n H) in
    let V ≔ boundary_n n (ProductFamily G H) in
    eq (FamMap U U)
      (map_compose U V U (endpoint_product_n n G H)
         (endpoint_product_out_n n G H)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k H in
    let W ≔ ProductFamily U V in
    let X ≔ boundary_n k (ProductFamily G H) in
    let Y ≔ ProductFamily (boundary_family U) (boundary_family V) in
    outer.ap (FamMap W W) (FamMap Y Y)
      (m ↦
       map_compose Y (boundary_family W) Y (endpoint_product_pack U V)
         (map_compose (boundary_family W) (boundary_family W) Y
            (map_boundary W W m) (endpoint_product_unpack U V)))
      (map_compose W X W (endpoint_product_n k G H)
         (endpoint_product_out_n k G H)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
      (endpoint_product_round k G H)]

def endpoint_product_round_back (n : Dim) (G H : Family)
  : let U ≔ ProductFamily (boundary_n n G) (boundary_n n H) in
    let V ≔ boundary_n n (ProductFamily G H) in
    eq (FamMap V V)
      (map_compose V U V (endpoint_product_out_n n G H)
         (endpoint_product_n n G H)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ ProductFamily (boundary_n k G) (boundary_n k H) in
    let V ≔ boundary_n k (ProductFamily G H) in
    outer.ap (FamMap V V) (FamMap (boundary_family V) (boundary_family V))
      (map_boundary V V)
      (map_compose V U V (endpoint_product_out_n k G H)
         (endpoint_product_n k G H)) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
      (endpoint_product_round_back k G H)]

{` Returning the distinguished axis to the outside and unpacking its
endpoints recovers the original separate endpoint cells. `}
def endpoint_axis_out_values (n : Dim) (G : Family)
  : let U ≔ boundary_n n G in
    let V ≔ boundary_n n (boundary_family G) in
    let W ≔ boundary_n n (ProductFamily G G) in
    let Y ≔ ProductFamily U U in
    eq (FamMap V Y)
      (map_compose V (boundary_family U) Y (endpoint_axis_out n G)
         (endpoint_pair U))
      (map_compose V W Y
         (map_n n (boundary_family G) (ProductFamily G G) (endpoint_pair G))
         (endpoint_product_out_n n G G))
  ≔
  let U ≔ boundary_n n G in
  let X ≔ boundary_family U in
  let V ≔ boundary_n n (boundary_family G) in
  let W ≔ boundary_n n (ProductFamily G G) in
  let Y ≔ ProductFamily U U in
  let I ≔ endpoint_axis_in n G in
  let O ≔ endpoint_axis_out n G in
  let P ≔ endpoint_product_n n G G in
  let Q ≔ endpoint_product_out_n n G G in
  let E ≔ endpoint_pair U in
  let M
    ≔ map_n n (boundary_family G) (ProductFamily G G) (endpoint_pair G) in
  let a ≔ map_compose V X Y O E in
  let b
    ≔ map_compose V X Y O (map_compose X W Y (map_compose X Y W E P) Q) in
  let c
    ≔ map_compose V X Y O (map_compose X W Y (map_compose X V W I M) Q) in
  let d ≔ map_compose V W Y M Q in
  eq.cat (FamMap V Y) a b d
    (eq.inv (FamMap V Y) b a
       (outer.ap (FamMap Y Y) (FamMap V Y) (h ↦ map_compose V Y Y a h)
          (map_compose Y W Y P Q) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
          (endpoint_product_round n G G)))
    (eq.cat (FamMap V Y) b c d
       (eq.inv (FamMap V Y) c b
          (outer.ap (FamMap X W) (FamMap V Y)
             (h ↦ map_compose V X Y O (map_compose X W Y h Q))
             (map_compose X V W I M) (map_compose X Y W E P)
             (endpoint_axis_values n G)))
       (outer.ap (FamMap V V) (FamMap V Y) (h ↦ map_compose V V Y h d)
          (map_compose V X V O I) (base ≔ s ↦ s, fibre ≔ s z ↦ z)
          (endpoint_axis_round_back n G)))
