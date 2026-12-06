import "root_eta"
import "../foundations/outer_fragment"
import "../foundations/dependent_equality"

{` Both square values have the same ordinary existing-axis projections.
Only the fresh observation differs. `}
def fresh_good : Br Edge e e ≔ [
| .root.1 ↦ rel Unit
| .root.2 ↦ rel Unit
| .root.p ↦ Unit⁽ᵖᵖ⁾]

def fresh_bad : Br Edge e e ≔ [
| .root.1 ↦ rel Unit
| .root.2 ↦ rel Unit
| .root.p ↦ sig (
    x .ungel : Empty )]

def fresh_existing1
  : eq (Br Type Unit Unit) (fresh_good .root.1) (fresh_bad .root.1)
  ≔ rfl.

def fresh_existing2
  : eq (Br Type Unit Unit) (fresh_good .root.2) (fresh_bad .root.2)
  ≔ rfl.

def Square : Type ≔ Br Edge e e

def Joint : Type ≔ sig ( one : Br Type Unit Unit, two : Br Type Unit Unit )

def joint_encode (q : Square) : Joint ≔ (one ≔ q .root.1, two ≔ q .root.2)

def cube_good : Br Square fresh_good fresh_good ≔ [
| .root.1 ↦ Unit⁽ᵖᵖ⁾
| .root.2 ↦ Unit⁽ᵖᵖ⁾
| .root.3 ↦ Unit⁽ᵖᵖ⁾
| .root.p ↦ Unit⁽ᵖᵖᵖ⁾]

def cube_bad : Br Square fresh_good fresh_good ≔ [
| .root.1 ↦ Unit⁽ᵖᵖ⁾
| .root.2 ↦ Unit⁽ᵖᵖ⁾
| .root.3 ↦ sig (
    x .ungel : Empty )
| .root.p ↦ Unit⁽ᵖᵖᵖ⁾]

def same_joint
  : eq (Br Joint (joint_encode fresh_good) (joint_encode fresh_good))
      (rel joint_encode cube_good) (rel joint_encode cube_bad)
  ≔ rfl.

def project_fresh_eq (x0 y0 x1 y1 : Square) (h0 : eq Square x0 y0)
  (h1 : eq Square x1 y1) (u : Br Square x0 x1) (v : Br Square y0 y1)
  (h2 : Br eq (rel Square) u v h0 h1)
  : eq (Type⁽ᵖᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾) (u .root.3) (v .root.3)
  ≔ match h2 [ rfl. ⤇ rfl. ]

def no_joint_outer_left_inverse (d : Joint → Square)
  (h : (x : Square) → eq Square (d (joint_encode x)) x)
  : Empty
  ≔
  let f : Square → Square ≔ x ↦ d (joint_encode x) in
  let k0
    ≔ project_fresh_eq (f fresh_good) fresh_good (f fresh_good) fresh_good
        (h fresh_good) (h fresh_good) (rel f cube_good) cube_good
        (rel h cube_good) in
  let k1
    ≔ project_fresh_eq (f fresh_good) fresh_good (f fresh_good) fresh_good
        (h fresh_good) (h fresh_good) (rel f cube_bad) cube_bad
        (rel h cube_bad) in
  let G ≔ Type⁽ᵖᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ in
  let k
    ≔ eq.cat G (cube_good .root.3) ((rel f cube_bad) .root.3)
        (cube_bad .root.3)
        (eq.inv G ((rel f cube_good) .root.3) (cube_good .root.3) k0) k1 in
  let v : rel Unit () () ≔ () in
  (outer.tr G (Q ↦ Q v v v v) (cube_good .root.3) (cube_bad .root.3) k ())
    .ungel
