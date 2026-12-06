import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "boundary_axes"

{` A replacement with a coherent outer unit. Replacing neither endpoint
returns the entire original witness, including its higher actions.
This is strictly more data than a chosen bridge or fixed-endpoint
replacement without the unit. `}
def UnitalEndpointReplacement (G : Family) : Type ≔ sig (
  replace : (r : BoundaryBase G) → BoundaryFibre G r →
            (a : G .fibre (r .s0)) (b : G .fibre (r .s1))
            → rel (G .fibre) (r .s2) a b,
  unit : (r : BoundaryBase G) (w : BoundaryFibre G r)
         → eq (BoundaryFibre G r) (replace r w (r .z0) (r .z1)) w )

{` Work with the replaced axis innermost. Change its two endpoint
bridges, but keep the entire mathematical bridge and the two
transverse boundary states. `}
def unital_transverse_base (G : Family)
  (q : BoundaryBase (boundary_family G))
  (a : rel (G .fibre) (q .s2 .s0) (q .s0 .z0) (q .s1 .z0))
  (b : rel (G .fibre) (q .s2 .s1) (q .s0 .z1) (q .s1 .z1))
  : Br (BoundaryBase G) (q .s0) (q .s1)
  ≔ (s0 ≔ q .s2 .s0, s1 ≔ q .s2 .s1, s2 ≔ q .s2 .s2, z0 ≔ a, z1 ≔ b)

{` Apply the actual higher action of replace. The resulting transverse
faces are self-replacements, so the supplied unit corrects them by outer
transport, not by new choices of mathematical bridges. `}
def unital_transverse (G : Family) (h : UnitalEndpointReplacement G)
  (q : BoundaryBase (boundary_family G))
  (w : BoundaryFibre (boundary_family G) q)
  (a : rel (G .fibre) (q .s2 .s0) (q .s0 .z0) (q .s1 .z0))
  (b : rel (G .fibre) (q .s2 .s1) (q .s0 .z1) (q .s1 .z1))
  : rel (BoundaryFibre G) (unital_transverse_base G q a b) (q .z0) (q .z1)
  ≔
  let X ≔ BoundaryFibre G (q .s0) in
  let Y ≔ BoundaryFibre G (q .s1) in
  let Z ≔ rel (BoundaryFibre G) (unital_transverse_base G q a b) in
  let u ≔ h .replace (q .s0) (q .z0) (q .s0 .z0) (q .s0 .z1) in
  let v ≔ h .replace (q .s1) (q .z1) (q .s1 .z0) (q .s1 .z1) in
  tr2 X Y Z u (q .z0) v (q .z1) (h .unit (q .s0) (q .z0))
    (h .unit (q .s1) (q .z1)) (rel (h .replace) (q .s2) w a b)

{` The unit itself has an actual higher action. Its graph equality
says precisely that the above transverse correction returns the
original interior when both supplied endpoint bridges are unchanged.
This is the essential closure law for internal induction. `}
def unital_transverse_unit (G : Family) (h : UnitalEndpointReplacement G)
  (q : BoundaryBase (boundary_family G))
  (w : BoundaryFibre (boundary_family G) q)
  : eq (BoundaryFibre (boundary_family G) q)
      (unital_transverse G h q w (q .s2 .z0) (q .s2 .z1)) w
  ≔
  let X ≔ BoundaryFibre G (q .s0) in
  let Y ≔ BoundaryFibre G (q .s1) in
  let Z ≔ rel (BoundaryFibre G) (q .s2) in
  let u ≔ h .replace (q .s0) (q .z0) (q .s0 .z0) (q .s0 .z1) in
  let v ≔ h .replace (q .s1) (q .z1) (q .s1 .z0) (q .s1 .z1) in
  graph_bridge X Y Z u (q .z0) v (q .z1) (h .unit (q .s0) (q .z0))
    (h .unit (q .s1) (q .z1))
    (rel (h .replace) (q .s2) w (q .s2 .z0) (q .s2 .z1)) w
    (rel (h .unit) (q .s2) w)

{` Exchange the two axes back. Unlike a projection of a square,
this gives the complete native square over the exact input base
bridge and both independently specified endpoint witnesses. `}
def unital_replace_next (G : Family) (h : UnitalEndpointReplacement G)
  (r : BoundaryBase (boundary_family G))
  (w : BoundaryFibre (boundary_family G) r) (a : BoundaryFibre G (r .s0))
  (b : BoundaryFibre G (r .s1))
  : rel (BoundaryFibre G) (r .s2) a b
  ≔
  let q ≔ swap_boundary_base G r in
  sym (unital_transverse G h q (sym w) a b)

def unital_replace_next_unit (G : Family) (h : UnitalEndpointReplacement G)
  (r : BoundaryBase (boundary_family G))
  (w : BoundaryFibre (boundary_family G) r)
  : eq (BoundaryFibre (boundary_family G) r)
      (unital_replace_next G h r w (r .z0) (r .z1)) w
  ≔
  let q ≔ swap_boundary_base G r in
  outer.ap (BoundaryFibre (boundary_family G) q)
    (BoundaryFibre (boundary_family G) r) (z ↦ sym z)
    (unital_transverse G h q (sym w) (q .s2 .z0) (q .s2 .z1)) (sym w)
    (unital_transverse_unit G h q (sym w))

def unital_boundary (G : Family) (h : UnitalEndpointReplacement G)
  : UnitalEndpointReplacement (boundary_family G)
  ≔ (
  replace ≔ unital_replace_next G h,
  unit ≔ unital_replace_next_unit G h)

{` Recursion is on the internal dimension. There is no native method
enumeration at each numeral and no assumed same-depth replacement. `}
def unital_at_n (n : Dim) (G : Family) (h : UnitalEndpointReplacement G)
  : UnitalEndpointReplacement (boundary_n n G)
  ≔ match n [
| zero. ↦ h
| suc. k ↦ unital_boundary (boundary_n k G) (unital_at_n k G h)]

def fill_from_unital (G : Family) (h : UnitalEndpointReplacement G)
  (f : FillAt zero. G) (r : BoundaryBase G)
  : BoundaryFibre G r
  ≔
  let s : BoundaryBase G ≔ (
    s0 ≔ r .s0,
    s1 ≔ r .s1,
    s2 ≔ r .s2,
    z0 ≔ f (r .s0),
    z1 ≔ f (r .s1)) in
  h .replace s (rel f (r .s2)) (r .z0) (r .z1)

def successor_from_unital (n : Dim) (G : Family)
  (h : UnitalEndpointReplacement G) (f : FillAt n G)
  : FillAt (suc. n) G
  ≔ fill_from_unital (boundary_n n G) (unital_at_n n G h) f

def all_fillers_from_unital (G : Family) (h : UnitalEndpointReplacement G)
  (f : FillAt zero. G) (n : Dim)
  : FillAt n G
  ≔ match n [
| zero. ↦ f
| suc. k ↦ successor_from_unital k G h (all_fillers_from_unital G h f k)]

{` One-sided units isolate the coherence problem. Together they are
sufficient for the original two-sided unit; no extensionality of
functions or native codata is used in this reduction. `}
def OneSidedUnitalReplacement (G : Family) : Type ≔ sig (
  source : (r : BoundaryBase G) → BoundaryFibre G r →
           (a : G .fibre (r .s0))
           → rel (G .fibre) (r .s2) a (r .z1),
  target : (r : BoundaryBase G) → BoundaryFibre G r →
           (b : G .fibre (r .s1))
           → rel (G .fibre) (r .s2) (r .z0) b,
  source_unit : (r : BoundaryBase G) (w : BoundaryFibre G r)
                → eq (BoundaryFibre G r) (source r w (r .z0)) w,
  target_unit : (r : BoundaryBase G) (w : BoundaryFibre G r)
                → eq (BoundaryFibre G r) (target r w (r .z1)) w )

def source_replaced_base (G : Family) (r : BoundaryBase G)
  (a : G .fibre (r .s0))
  : BoundaryBase G
  ≔ (s0 ≔ r .s0, s1 ≔ r .s1, s2 ≔ r .s2, z0 ≔ a, z1 ≔ r .z1)

def combine_one_sided (G : Family) (h : OneSidedUnitalReplacement G)
  (r : BoundaryBase G) (w : BoundaryFibre G r) (a : G .fibre (r .s0))
  (b : G .fibre (r .s1))
  : rel (G .fibre) (r .s2) a b
  ≔ h .target (source_replaced_base G r a) (h .source r w a) b

def combine_one_sided_unit (G : Family) (h : OneSidedUnitalReplacement G)
  (r : BoundaryBase G) (w : BoundaryFibre G r)
  : eq (BoundaryFibre G r) (combine_one_sided G h r w (r .z0) (r .z1)) w
  ≔
  let X ≔ BoundaryFibre G r in
  let u ≔ h .source r w (r .z0) in
  let t : X → X ≔ z ↦ h .target r z (r .z1) in
  eq.cat X (t u) (t w) w (outer.ap X X t u w (h .source_unit r w))
    (h .target_unit r w)

def unital_from_one_sided (G : Family) (h : OneSidedUnitalReplacement G)
  : UnitalEndpointReplacement G
  ≔ (replace ≔ combine_one_sided G h, unit ≔ combine_one_sided_unit G h)

def one_sided_from_unital (G : Family) (h : UnitalEndpointReplacement G)
  : OneSidedUnitalReplacement G
  ≔ (
  source ≔ r w a ↦ h .replace r w a (r .z1),
  target ≔ r w b ↦ h .replace r w (r .z0) b,
  source_unit ≔ h .unit,
  target_unit ≔ h .unit)

def successor_from_one_sided (n : Dim) (G : Family)
  (h : OneSidedUnitalReplacement G) (f : FillAt n G)
  : FillAt (suc. n) G
  ≔ successor_from_unital n G (unital_from_one_sided G h) f
