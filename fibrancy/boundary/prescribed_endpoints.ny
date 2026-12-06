import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "parameter_factor"
import "product_boundary"
import "endpoint_pack"
import "endpoint_axes"

{` A complete state and its actual witness. Equalities below include
both; no extensionality of functions or codata is used. `}
def TotalSpace (G : Family) : Type ≔ Pair (G .base) (G .fibre)

def total_space_map (G H : Family) (m : FamMap G H) (u : TotalSpace G)
  : TotalSpace H
  ≔ (m .base (u .fst), m .fibre (u .fst) (u .snd))

def total_space_map_path (G H : Family) (m p : FamMap G H)
  (h : eq (FamMap G H) m p) (u : TotalSpace G)
  : eq (TotalSpace H) (total_space_map G H m u) (total_space_map G H p u)
  ≔ outer.ap (FamMap G H) (TotalSpace H) (k ↦ total_space_map G H k u) m p
      h

def total_space_align (G : Family) (s t : G .base) (p : eq (G .base) s t)
  (z : G .fibre t)
  : eq (TotalSpace G)
      (s, outer.tr (G .base) (G .fibre) t s (eq.inv (G .base) s t p) z)
      (t, z)
  ≔ match p [ rfl. ↦ rfl. ]

{` Start with an ordinary outermost-axis relative witness and two new
endpoint values at its actual original endpoint states. Rotate all old
data and align the newly packed pair along the checked map equality. `}
def prescribed_endpoint_base_path (n : Dim) (G : Family)
  (r : BoundaryBase (boundary_n n G))
  : let U ≔ boundary_n n G in
    let V ≔ boundary_n n (ProductFamily G G) in
    let m
      ≔ map_n n (boundary_family G) (ProductFamily G G) (endpoint_pair G)
      in
    eq (V .base) (m .base (endpoint_axis_in n G .base r))
      (endpoint_product_n n G G .base (r .s0, r .s1))
  ≔
  let U ≔ boundary_n n G in
  let X ≔ boundary_family U in
  let Y ≔ ProductFamily U U in
  let V ≔ boundary_n n (ProductFamily G G) in
  let Z ≔ boundary_n n (boundary_family G) in
  let m
    ≔ map_n n (boundary_family G) (ProductFamily G G) (endpoint_pair G) in
  outer.ap (FamMap X V) (V .base) (k ↦ k .base r)
    (map_compose X Z V (endpoint_axis_in n G) m)
    (map_compose X Y V (endpoint_pair U) (endpoint_product_n n G G))
    (endpoint_axis_values n G)

def prescribed_endpoint_pack (n : Dim) (G : Family)
  (u : TotalSpace (EndpointReplacement (boundary_n n G)))
  : TotalSpace (EndpointReplacementAt n G)
  ≔
  let U ≔ boundary_n n G in
  let V ≔ boundary_n n (ProductFamily G G) in
  let m
    ≔ map_n n (boundary_family G) (ProductFamily G G) (endpoint_pair G) in
  let r ≔ u .fst .fst in
  let s ≔ endpoint_axis_in n G .base r in
  let t ≔ endpoint_product_n n G G .base (r .s0, r .s1) in
  let v ≔ endpoint_product_n n G G .fibre (r .s0, r .s1) (u .fst .snd) in
  ((s,
    outer.tr (V .base) (V .fibre) t (m .base s)
      (eq.inv (V .base) (m .base s) t (prescribed_endpoint_base_path n G r))
      v),
   endpoint_axis_in n G .fibre r (u .snd))

def prescribed_endpoint_new_law (n : Dim) (G : Family)
  (u : TotalSpace (EndpointReplacement (boundary_n n G)))
  : let U ≔ boundary_n n G in
    let V ≔ boundary_n n (ProductFamily G G) in
    let X ≔ boundary_n n (boundary_family G) in
    let m
      ≔ map_n n (boundary_family G) (ProductFamily G G) (endpoint_pair G)
      in
    eq (TotalSpace V)
      (total_space_map (EndpointReplacementAt n G) V
         (replacement_new X V m) (prescribed_endpoint_pack n G u))
      (total_space_map (ProductFamily U U) V (endpoint_product_n n G G)
         ((u .fst .fst .s0, u .fst .fst .s1), u .fst .snd))
  ≔
  let V ≔ boundary_n n (ProductFamily G G) in
  let m
    ≔ map_n n (boundary_family G) (ProductFamily G G) (endpoint_pair G) in
  let r ≔ u .fst .fst in
  let s ≔ m .base (endpoint_axis_in n G .base r) in
  let t ≔ endpoint_product_n n G G .base (r .s0, r .s1) in
  total_space_align V s t (prescribed_endpoint_base_path n G r)
    (endpoint_product_n n G G .fibre (r .s0, r .s1) (u .fst .snd))

{` Actual full output over the resulting boundary, now expressed with
the requested axis outermost. The other faces may be rebuilt. `}
def prescribed_endpoint_apply (n : Dim) (G : Family)
  (p : FamMap (EndpointReplacement G) (boundary_family G))
  (u : TotalSpace (EndpointReplacement (boundary_n n G)))
  : TotalSpace (boundary_family (boundary_n n G))
  ≔
  let X ≔ boundary_n n (boundary_family G) in
  let Y ≔ boundary_family (boundary_n n G) in
  let a
    ≔ replacement_apply_n n (boundary_family G) (ProductFamily G G)
        (boundary_family G) (endpoint_pair G) p in
  total_space_map X Y (endpoint_axis_out n G)
    (total_space_map (EndpointReplacementAt n G) X a
       (prescribed_endpoint_pack n G u))

{` Recover both independently specified complete endpoint cells. The
output base bridge itself is not asserted equal to the old one. `}
def prescribed_endpoint_values (n : Dim) (G : Family)
  (p : FamMap (EndpointReplacement G) (boundary_family G))
  (h : eq (FamMap (EndpointReplacement G) (ProductFamily G G))
         (map_compose (EndpointReplacement G) (boundary_family G)
            (ProductFamily G G) p (endpoint_pair G))
         (replacement_new (boundary_family G) (ProductFamily G G)
            (endpoint_pair G)))
  (u : TotalSpace (EndpointReplacement (boundary_n n G)))
  : let U ≔ boundary_n n G in
    let Y ≔ ProductFamily U U in
    eq (TotalSpace Y)
      (total_space_map (boundary_family U) Y (endpoint_pair U)
         (prescribed_endpoint_apply n G p u))
      ((u .fst .fst .s0, u .fst .fst .s1), u .fst .snd)
  ≔
  let U ≔ boundary_n n G in
  let X ≔ boundary_n n (boundary_family G) in
  let V ≔ boundary_n n (ProductFamily G G) in
  let Z ≔ boundary_family U in
  let Y ≔ ProductFamily U U in
  let W ≔ EndpointReplacementAt n G in
  let m
    ≔ map_n n (boundary_family G) (ProductFamily G G) (endpoint_pair G) in
  let a
    ≔ replacement_apply_n n (boundary_family G) (ProductFamily G G)
        (boundary_family G) (endpoint_pair G) p in
  let v ≔ prescribed_endpoint_pack n G u in
  let w ≔ total_space_map W X a v in
  let O ≔ endpoint_axis_out n G in
  let Q ≔ endpoint_product_out_n n G G in
  let P ≔ endpoint_product_n n G G in
  let E ≔ endpoint_pair U in
  let z : TotalSpace Y ≔ ((u .fst .fst .s0, u .fst .fst .s1), u .fst .snd)
  in
  let b ≔ total_space_map Z Y E (total_space_map X Z O w) in
  let c ≔ total_space_map V Y Q (total_space_map X V m w) in
  let d
    ≔ total_space_map V Y Q (total_space_map W V (replacement_new X V m) v)
    in
  let e ≔ total_space_map V Y Q (total_space_map Y V P z) in
  eq.cat (TotalSpace Y) b c z
    (total_space_map_path X Y (map_compose X Z Y O E)
       (map_compose X V Y m Q) (endpoint_axis_out_values n G) w)
    (eq.cat (TotalSpace Y) c d z
       (outer.ap (TotalSpace V) (TotalSpace Y) (total_space_map V Y Q)
          (total_space_map X V m w)
          (total_space_map W V (replacement_new X V m) v)
          (total_space_map_path W V (map_compose W X V a m)
             (replacement_new X V m)
             (replacement_apply_new_n n (boundary_family G)
                (ProductFamily G G) (endpoint_pair G) p h) v))
       (eq.cat (TotalSpace Y) d e z
          (outer.ap (TotalSpace V) (TotalSpace Y) (total_space_map V Y Q)
             (total_space_map W V (replacement_new X V m) v)
             (total_space_map Y V P z) (prescribed_endpoint_new_law n G u))
          (total_space_map_path Y Y (map_compose Y V Y P Q)
             (base ≔ s ↦ s, fibre ≔ s z ↦ z) (endpoint_product_round n G G)
             z)))

{` Reindex the complete output along its endpoint recovery equality.
This returns the exact requested endpoints and an actual chosen base
bridge. It deliberately does not claim that bridge is the old one. `}
def EndpointBridge (G : Family) (v : TotalSpace (ProductFamily G G)) : Type
  ≔ Pair (Br (G .base) (v .fst .fst) (v .fst .snd))
      (p ↦ rel (G .fibre) p (v .snd .fst) (v .snd .snd))

def endpoint_bridge_view (G : Family) (w : TotalSpace (boundary_family G))
  : EndpointBridge G
      (total_space_map (boundary_family G) (ProductFamily G G)
         (endpoint_pair G) w)
  ≔ (w .fst .s2, w .snd)

def bridge_with_prescribed_endpoints (n : Dim) (G : Family)
  (p : FamMap (EndpointReplacement G) (boundary_family G))
  (h : eq (FamMap (EndpointReplacement G) (ProductFamily G G))
         (map_compose (EndpointReplacement G) (boundary_family G)
            (ProductFamily G G) p (endpoint_pair G))
         (replacement_new (boundary_family G) (ProductFamily G G)
            (endpoint_pair G)))
  (u : TotalSpace (EndpointReplacement (boundary_n n G)))
  : EndpointBridge (boundary_n n G)
      ((u .fst .fst .s0, u .fst .fst .s1), u .fst .snd)
  ≔
  let U ≔ boundary_n n G in
  let Y ≔ ProductFamily U U in
  let w ≔ prescribed_endpoint_apply n G p u in
  outer.tr (TotalSpace Y) (EndpointBridge U)
    (total_space_map (boundary_family U) Y (endpoint_pair U) w)
    ((u .fst .fst .s0, u .fst .fst .s1), u .fst .snd)
    (prescribed_endpoint_values n G p h u) (endpoint_bridge_view U w)
