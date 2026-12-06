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

{` A complete fibre presentation over its first observation family.
The full equivalence retains the dependent second component. `}
def DepSplit (G H : Family) : Type ≔ sig (
  base : G .base → H .base,
  code : (s : G .base) → H .fibre (base s) → Type,
  equiv : (s : G .base)
          → Eqv (G .fibre s) (Pair (H .fibre (base s)) (code s)) )

def split_first_map (G H : Family) (d : DepSplit G H) : FamMap G H ≔ (
  base ≔ d .base,
  fibre ≔ s z ↦ d .equiv s .to z .fst)

def dep_boundary (G H : Family) (d : DepSplit G H)
  : DepSplit (boundary_family G) (boundary_family H)
  ≔ (
  base ≔ (map_boundary G H (split_first_map G H d)) .base,
  code ≔ r v ↦
    (rel (d .code) (r .s2)) v (d .equiv (r .s0) .to (r .z0) .snd)
      (d .equiv (r .s1) .to (r .z1) .snd),
  equiv ≔ r ↦
    let A0 ≔ G .fibre (r .s0) in
    let A1 ≔ G .fibre (r .s1) in
    let A2 ≔ rel (G .fibre) (r .s2) in
    let X0 ≔ H .fibre (d .base (r .s0)) in
    let X1 ≔ H .fibre (d .base (r .s1)) in
    let X2 ≔ rel (H .fibre) (rel (d .base) (r .s2)) in
    let C0 ≔ d .code (r .s0) in
    let C1 ≔ d .code (r .s1) in
    let C2 ≔ rel (d .code) (r .s2) in
    let e0 ≔ d .equiv (r .s0) in
    let e1 ≔ d .equiv (r .s1) in
    let e2 ≔ rel (d .equiv) (r .s2) in
    let w0 ≔ e0 .to (r .z0) in
    let w1 ≔ e1 .to (r .z1) in
    let U ≔ A2 (r .z0) (r .z1) in
    let V ≔ rel Pair X2 C2 w0 w1 in
    let W ≔ Pair (X2 (w0 .fst) (w1 .fst)) (x ↦ C2 x (w0 .snd) (w1 .snd)) in
    compose_eqv U V W
      (point_eqv A0 A1 (Pair X0 C0) (Pair X1 C1) A2 (rel Pair X2 C2) e0 e1
         e2 (r .z0) (r .z1))
      (pair_bridge_eqv X0 X1 X2 C0 C1 C2 (w0 .fst) (w1 .fst) (w0 .snd)
         (w1 .snd)))

{` The first projection of the new equivalence is exactly the higher
action of the old projection, including its arbitrary endpoints. `}
def dep_boundary_first (G H : Family) (d : DepSplit G H)
  : eq (FamMap (boundary_family G) (boundary_family H))
      (split_first_map (boundary_family G) (boundary_family H)
         (dep_boundary G H d)) (map_boundary G H (split_first_map G H d))
  ≔ rfl.

def dep_split_n (n : Dim) (G H : Family) (d : DepSplit G H)
  : DepSplit (boundary_n n G) (boundary_n n H)
  ≔ match n [
| zero. ↦ d
| suc. k ↦
    dep_boundary (boundary_n k G) (boundary_n k H) (dep_split_n k G H d)]

def dep_split_first_n (n : Dim) (G H : Family) (d : DepSplit G H)
  : eq (FamMap (boundary_n n G) (boundary_n n H))
      (split_first_map (boundary_n n G) (boundary_n n H)
         (dep_split_n n G H d)) (map_n n G H (split_first_map G H d))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let U ≔ boundary_n k G in
    let V ≔ boundary_n k H in
    outer.ap (FamMap U V) (FamMap (boundary_family U) (boundary_family V))
      (map_boundary U V) (split_first_map U V (dep_split_n k G H d))
      (map_n k G H (split_first_map G H d)) (dep_split_first_n k G H d)]

{` Reindex the decomposition over the actual projected map, rather
than identifying its boundary base judgmentally at variable depth. `}
def OverSplit (G H : Family) (m : FamMap G H) : Type ≔ sig (
  code : (s : G .base) → H .fibre (m .base s) → Type,
  equiv : (s : G .base)
          → Eqv (G .fibre s) (Pair (H .fibre (m .base s)) (code s)),
  first : (s : G .base) (z : G .fibre s)
          → eq (H .fibre (m .base s)) (equiv s .to z .fst) (m .fibre s z) )

def dep_over (G H : Family) (d : DepSplit G H) (m : FamMap G H)
  (p : eq (FamMap G H) (split_first_map G H d) m)
  : OverSplit G H m
  ≔ match p [
| rfl. ↦ (code ≔ d .code, equiv ≔ d .equiv, first ≔ s z ↦ rfl.)]

def dep_over_n (n : Dim) (G H : Family) (d : DepSplit G H)
  : OverSplit (boundary_n n G) (boundary_n n H)
      (map_n n G H (split_first_map G H d))
  ≔ dep_over (boundary_n n G) (boundary_n n H) (dep_split_n n G H d)
      (map_n n G H (split_first_map G H d)) (dep_split_first_n n G H d)

{` Packing returns the supplied first observation by an outer path. `}
def over_pack_first (G H : Family) (m : FamMap G H) (d : OverSplit G H m)
  (s : G .base) (v : H .fibre (m .base s)) (w : d .code s v)
  : eq (H .fibre (m .base s)) (m .fibre s (d .equiv s .fro (v, w))) v
  ≔
  let X ≔ H .fibre (m .base s) in
  let Y ≔ Pair X (d .code s) in
  let z ≔ d .equiv s .fro (v, w) in
  let t ≔ d .equiv s .to z in
  eq.cat X (m .fibre s z) (t .fst) v
    (eq.inv X (t .fst) (m .fibre s z) (d .first s z))
    (outer.ap Y X (u ↦ u .fst) t (v, w) (d .equiv s .to_fro (v, w)))
