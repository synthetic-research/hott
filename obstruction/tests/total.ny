import "outer_fragment"

def Contr (A : Type) : Type ≔ sig ( center : A, contract : (a : A) → eq A a center )
def Total (A : Type) : Type ≔ codata [
| x .center : A
| x .id.p : (a0 : A.0) (a1 : A.1) → Total (A.2 a0 a1) ]

def bridge_back (A0 A1 : Type) (A2 : Br Type A0 A1) (a0 c0 : A0) (a1 c1 : A1)
  (p0 : eq A0 a0 c0) (p1 : eq A1 a1 c1) (c2 : A2 c0 c1) : A2 a0 a1
  ≔ match p0, p1 [ rfl., rfl. ↦ c2 ]

def bridge_back_eq (A0 A1 : Type) (A2 : Br Type A0 A1) (a0 c0 : A0) (a1 c1 : A1)
  (p0 : eq A0 a0 c0) (p1 : eq A1 a1 c1) (a2 : A2 a0 a1) (c2 : A2 c0 c1)
  (p2 : Br eq A2 a2 c2 p0 p1)
  : eq (A2 a0 a1) a2 (bridge_back A0 A1 A2 a0 c0 a1 c1 p0 p1 c2)
  ≔ match p2 [ rfl. ⤇ rfl. ]

def contrBridge (A0 A1 : Type) (A2 : Br Type A0 A1)
  (c0 : Contr A0) (c1 : Contr A1) (c2 : Br Contr A2 c0 c1)
  (a0 : A0) (a1 : A1) : Contr (A2 a0 a1)
  ≔ (center ≔ bridge_back A0 A1 A2 a0 (c0 .center) a1 (c1 .center)
      (c0 .contract a0) (c1 .contract a1) (c2 .center),
     contract ≔ p ↦ bridge_back_eq A0 A1 A2 a0 (c0 .center) a1 (c1 .center)
      (c0 .contract a0) (c1 .contract a1) p (c2 .center) (c2 .contract p))

def totalContr (A : Type) (c : Contr A) : Total A ≔ [
| .center ↦ c .center
| .id.p ↦ a b ↦ totalContr (A.2 a b) (contrBridge A.0 A.1 A.2 c.0 c.1 c.2 a b) ]
def isBisim (A B : Type) (R : A → B → Type) : Type ≔ codata [
| x .trr : A → B
| x .liftr : (a : A) → R a (x .trr a)
| x .trl : B → A
| x .liftl : (b : B) → R (x .trl b) b
| x .id.p : (a0 : A.0) (b0 : B.0) (r0 : R.0 a0 b0) (a1 : A.1) (b1 : B.1)
    (r1 : R.1 a1 b1) → isBisim (A.2 a0 a1) (B.2 b0 b1) (a2 b2 ↦ R.2 a2 b2 r0 r1) ]

def allBisim (A B : Type) (R : A → B → Type) (ta : Total A) (tb : Total B)
  (tr : (a : A) (b : B) → Total (R a b)) : isBisim A B R ≔ [
| .trr ↦ a ↦ tb .center
| .liftr ↦ a ↦ tr a (tb .center) .center
| .trl ↦ b ↦ ta .center
| .liftl ↦ b ↦ tr (ta .center) b .center
| .id.p ↦ a0 b0 r0 a1 b1 r1 ↦
  allBisim (A.2 a0 a1) (B.2 b0 b1) (a2 b2 ↦ R.2 a2 b2 r0 r1)
    (ta.2 .id a0 a1) (tb.2 .id b0 b1) (a2 b2 ↦ tr.2 a2 b2 .id r0 r1) ]

