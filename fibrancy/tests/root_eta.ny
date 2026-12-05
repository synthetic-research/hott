import "outer_fragment"
import "local"

def Unit : Type ≔ sig ()
def Empty : Type ≔ data []
def Gel (A B : Type) (R : A → B → Type) : Br Type A B ≔ sig (x .ungel : R x.0 x.1)

def Root : Type ≔ codata [ x .root.p : Type ]
def r : Root ≔ [ .root.p ↦ Unit ]
def Edge : Type ≔ Br Root r r

def rootEncode (e : Edge) : Type ≔ e .root
def rootDecode (A : Type) : Edge ≔ [ .root.1 ↦ A | .root.p ↦ rel Unit ]
def rootRound (A : Type) : eq Type (rootEncode (rootDecode A)) A ≔ rfl.
def e : Edge ≔ rootDecode Unit

def p : Br Edge e e ≔ [
| .root.1 ↦ rel Unit
| .root.2 ↦ Gel Unit Unit (a b ↦ Empty)
| .root.p ↦ Unit⁽ᵖᵖ⁾]

def rootRebuild (x : Edge) : Edge ≔ rootDecode (rootEncode x)
def rebuiltCross : eq (Br Type Unit Unit) ((rel rootRebuild p) .root.2) (rel Unit) ≔ rfl.

def originalCross : eq (Br Type Unit Unit) (p .root.2) (Gel Unit Unit (a b ↦ Empty)) ≔ rfl.

def projectCrossEq (x0 y0 x1 y1 : Edge)
  (h0 : eq Edge x0 y0) (h1 : eq Edge x1 y1)
  (u : Br Edge x0 x1) (v : Br Edge y0 y1)
  (h2 : Br eq (rel Edge) u v h0 h1)
  : eq (Br Type Unit Unit) (u .root.2) (v .root.2)
  ≔ match h2 [ rfl. ⤇ rfl. ]

def RootEta : Type ≔ (x : Edge) → eq Edge (rootRebuild x) x

def noRootEta (h : RootEta) : Empty ≔
  let k ≔ projectCrossEq (rootRebuild e) e (rootRebuild e) e (h e) (h e)
     (rel rootRebuild p) p (rel h p) in
  (outer.tr (Br Type Unit Unit) (G ↦ G () ()) (rel Unit) (Gel Unit Unit (a b ↦ Empty)) k ()) .ungel

{` Two square values have the same retained root observation but distinct
   transverse observations. Thus no choice of decoder can give an outer
   left inverse to this encoder. `}
def pGood : Br Edge e e ≔ [
| .root.1 ↦ rel Unit
| .root.2 ↦ rel Unit
| .root.p ↦ Unit⁽ᵖᵖ⁾]

def sameEncoded : eq (Br Type Unit Unit) (rel rootEncode pGood) (rel rootEncode p) ≔ rfl.

def noOuterLeftInverse (d : Type → Edge)
  (h : (x : Edge) → eq Edge (d (rootEncode x)) x) : Empty ≔
  let f : Edge → Edge ≔ x ↦ d (rootEncode x) in
  let k0 ≔ projectCrossEq (f e) e (f e) e (h e) (h e)
    (rel f pGood) pGood (rel h pGood) in
  let k1 ≔ projectCrossEq (f e) e (f e) e (h e) (h e)
    (rel f p) p (rel h p) in
  let G ≔ Br Type Unit Unit in
  let k ≔ eq.cat G (rel Unit) ((rel f p) .root.2) (Gel Unit Unit (a b ↦ Empty))
    (eq.inv G ((rel f pGood) .root.2) (rel Unit) k0) k1 in
  (outer.tr G (Q ↦ Q () ()) (rel Unit) (Gel Unit Unit (a b ↦ Empty)) k ()) .ungel
