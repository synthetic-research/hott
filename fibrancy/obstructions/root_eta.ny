import "../foundations/outer_fragment"
import "../foundations/dependent_equality"

def Unit : Type ≔ sig ()

def Empty : Type ≔ data []

def Gel (A B : Type) (R : A → B → Type) : Br Type A B ≔ sig (
  x .ungel : R x.0 x.1 )

def Root : Type ≔ codata [ x .root.p : Type ]

def r : Root ≔ [ .root.p ↦ Unit ]

def Edge : Type ≔ Br Root r r

def root_encode (e : Edge) : Type ≔ e .root

def root_decode (A : Type) : Edge ≔ [ .root.1 ↦ A | .root.p ↦ rel Unit ]

def root_round (A : Type) : eq Type (root_encode (root_decode A)) A ≔ rfl.

def e : Edge ≔ root_decode Unit

def p : Br Edge e e ≔ [
| .root.1 ↦ rel Unit
| .root.2 ↦ Gel Unit Unit (a b ↦ Empty)
| .root.p ↦ Unit⁽ᵖᵖ⁾]

def root_rebuild (x : Edge) : Edge ≔ root_decode (root_encode x)

def rebuilt_cross
  : eq (Br Type Unit Unit) ((rel root_rebuild p) .root.2) (rel Unit)
  ≔ rfl.

def original_cross
  : eq (Br Type Unit Unit) (p .root.2) (Gel Unit Unit (a b ↦ Empty))
  ≔ rfl.

def project_cross_eq (x0 y0 x1 y1 : Edge) (h0 : eq Edge x0 y0)
  (h1 : eq Edge x1 y1) (u : Br Edge x0 x1) (v : Br Edge y0 y1)
  (h2 : Br eq (rel Edge) u v h0 h1)
  : eq (Br Type Unit Unit) (u .root.2) (v .root.2)
  ≔ match h2 [ rfl. ⤇ rfl. ]

def RootEta : Type ≔ (x : Edge) → eq Edge (root_rebuild x) x

def no_root_eta (h : RootEta) : Empty ≔
  let k
    ≔ project_cross_eq (root_rebuild e) e (root_rebuild e) e (h e) (h e)
        (rel root_rebuild p) p (rel h p) in
  (outer.tr (Br Type Unit Unit) (G ↦ G () ()) (rel Unit)
     (Gel Unit Unit (a b ↦ Empty)) k ()) .ungel

{` Two square values have the same retained root observation but distinct
transverse observations. Thus no choice of decoder can give an outer
left inverse to this encoder. `}
def p_good : Br Edge e e ≔ [
| .root.1 ↦ rel Unit
| .root.2 ↦ rel Unit
| .root.p ↦ Unit⁽ᵖᵖ⁾]

def same_encoded
  : eq (Br Type Unit Unit) (rel root_encode p_good) (rel root_encode p)
  ≔ rfl.

def no_outer_left_inverse (d : Type → Edge)
  (h : (x : Edge) → eq Edge (d (root_encode x)) x)
  : Empty
  ≔
  let f : Edge → Edge ≔ x ↦ d (root_encode x) in
  let k0
    ≔ project_cross_eq (f e) e (f e) e (h e) (h e) (rel f p_good) p_good
        (rel h p_good) in
  let k1
    ≔ project_cross_eq (f e) e (f e) e (h e) (h e) (rel f p) p (rel h p) in
  let G ≔ Br Type Unit Unit in
  let k
    ≔ eq.cat G (rel Unit) ((rel f p) .root.2) (Gel Unit Unit (a b ↦ Empty))
        (eq.inv G ((rel f p_good) .root.2) (rel Unit) k0) k1 in
  (outer.tr G (Q ↦ Q () ()) (rel Unit) (Gel Unit Unit (a b ↦ Empty)) k ())
    .ungel
