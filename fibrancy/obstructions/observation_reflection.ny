import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/bridge_equivalence"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "root_eta"
import "joint_projection_obstruction"

{` A uniform reflection of outer equality is much stronger than
injectivity on closed vertices. Its higher action must reflect
equality of complete relative values at fixed prescribed faces. `}
def FibreReflects (G H : Family) (m : FamMap G H) : Type
  ≔ (s : G .base) (u v : G .fibre s)
    → eq (H .fibre (m .base s)) (m .fibre s u) (m .fibre s v)
    → eq (G .fibre s) u v

def reflect_boundary (G H : Family) (m : FamMap G H)
  (h : FibreReflects G H m)
  : FibreReflects (boundary_family G) (boundary_family H) (map_boundary G H m)
  ≔ r u v p ↦
    let X0 ≔ G .fibre (r .s0) in
    let X1 ≔ G .fibre (r .s1) in
    let X2 ≔ rel (G .fibre) (r .s2) in
    let Y0 ≔ H .fibre (m .base (r .s0)) in
    let Y1 ≔ H .fibre (m .base (r .s1)) in
    let Y2 ≔ rel (H .fibre) (rel (m .base) (r .s2)) in
    let a ≔ r .z0 in
    let b ≔ r .z1 in
    let c ≔ m .fibre (r .s0) a in
    let d ≔ m .fibre (r .s1) b in
    let f ≔ rel (m .fibre) (r .s2) in
    let k0 ≔ h (r .s0) a a rfl. in
    let k1 ≔ h (r .s1) b b rfl. in
    let z ≔ tr2 X0 X1 X2 a a b b k0 k1 u in
    let p0 ≔ graph_unbridge Y0 Y1 Y2 c c d d rfl. rfl. (f u) (f u) rfl. in
    let p1 ≔ graph_unbridge Y0 Y1 Y2 c c d d rfl. rfl. (f u) (f v) p in
    let q0 ≔ graph_bridge X0 X1 X2 a a b b k0 k1 u u
      (rel h (r .s2) u u p0) in
    let q1 ≔ graph_bridge X0 X1 X2 a a b b k0 k1 u v
      (rel h (r .s2) u v p1) in
    eq.cat (X2 a b) u z v (eq.inv (X2 a b) z u q0) q1

{` No reflexivity computation law for h is required: the two
possibly nontrivial endpoint loops are the same in both graph
comparisons and cancel. This iterates on internal Dim. `}
def reflect_n (n : Dim) (G H : Family) (m : FamMap G H)
  (h : FibreReflects G H m)
  : FibreReflects (boundary_n n G) (boundary_n n H) (map_n n G H m)
  ≔ match n [
| zero. ↦ h
| suc. k ↦
    reflect_boundary (boundary_n k G) (boundary_n k H)
      (map_n k G H m) (reflect_n k G H m h)]

{` The two earlier lost-observation examples can now be used
against ANY uniform equality reflector, not just a decoder
with an outer round-trip law. `}
def ConstantFamily (A : Type) : Family ≔ (base ≔ Unit, fibre ≔ s ↦ A)

def constant_observer (A B : Type) (f : A → B)
  : FamMap (ConstantFamily A) (ConstantFamily B)
  ≔ (base ≔ s ↦ (), fibre ≔ s a ↦ f a)

def reflect_observer_bridge (A B : Type) (f : A → B)
  (h : (x y : A) → eq B (f x) (f y) → eq A x y)
  (a b : A) (u v : Br A a b)
  (p : eq (Br B (f a) (f b)) (rel f u) (rel f v))
  : eq (Br A a b) u v
  ≔ reflect_boundary (ConstantFamily A) (ConstantFamily B)
      (constant_observer A B f) (s ↦ h)
      (s0 ≔ (), s1 ≔ (), s2 ≔ (), z0 ≔ a, z1 ≔ b) u v p

def no_root_observation_reflection
  (h : (x y : Edge) → eq Type (RootCode x) (RootCode y) → eq Edge x y)
  : Empty
  ≔
  let k ≔ reflect_observer_bridge Edge Type RootCode h e e p_good p same_encoded in
  let G ≔ Br Type Unit Unit in
  let q ≔ outer.ap (Br Edge e e) G (z ↦ z .root.2) p_good p k in
  (outer.tr G (Q ↦ Q () ()) (rel Unit) (Gel Unit Unit (a b ↦ Empty)) q ())
    .ungel

def no_joint_observation_reflection
  (h : (x y : Square) → eq Joint (joint_encode x) (joint_encode y) → eq Square x y)
  : Empty
  ≔
  let k ≔ reflect_observer_bridge Square Joint joint_encode h
    fresh_good fresh_good cube_good cube_bad same_joint in
  let G ≔ Type⁽ᵖᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ in
  let q ≔ outer.ap (Br Square fresh_good fresh_good) G (z ↦ z .root.3)
    cube_good cube_bad k in
  let v : rel Unit () () ≔ () in
  (outer.tr G (Q ↦ Q v v v v) (cube_good .root.3) (cube_bad .root.3) q ())
    .ungel
