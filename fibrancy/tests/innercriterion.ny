import "bridgeiso"
import "backtransfer"
import "outercriterion"
import "outer_fragment"
import "local"
import "contraction"
import "transfer"
import "uniformlocal"
import "totalcriterion"
import "fiberstep"
import "backwardstep"
import "innercontract"

{` The prior arbitrary-boundary constructions provide inner contractions
   of the entire comparison fibres, not only local observation packages. `}
def forwardCenter (s : ForwardState) : ForwardFiber s ≔
  (transfer (s .A) (s .B) (s .e) (s .Af), transferCompare (s .A) (s .B) (s .e) (s .Af))

def forwardInner (s : ForwardState) : InnerContr (ForwardFiber s) ≔ (
  center ≔ forwardCenter s,
  contract ≔ z ↦ canonical (s0 ≔ s, s1 ≔ s, s2 ≔ rel s, z0 ≔ z, z1 ≔ forwardCenter s))

def backwardCenter (s : BackState) : BackFiber s ≔
  (backTransfer (s .A) (s .B) (s .e) (s .Bf), backCompare (s .A) (s .B) (s .e) (s .Bf))

def backwardInner (s : BackState) : InnerContr (BackFiber s) ≔ (
  center ≔ backwardCenter s,
  contract ≔ z ↦ backCanonical (s0 ≔ s, s1 ≔ s, s2 ≔ rel s, z0 ≔ z, z1 ≔ backwardCenter s))

{` The exact alternative to Total11 for these special fibres. `}
def FibFiberFibrancy (A B : Type) (e : Eqv A B) : Type ≔ sig (
  fr : (Af : isFibrant A) → isFibrant (ForwardFiber (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af)),
  fl : (Bf : isFibrant B) → isFibrant (BackFiber (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf)))

def fibTotalFromFiberFibrancy (A B : Type) (e : Eqv A B) (f : FibFiberFibrancy A B e) : FibTotal11 A B e ≔ (
  cr ≔ Af ↦ let s : ForwardState ≔ (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af) in
    innerTotal (ForwardFiber s) (f .fr Af) (forwardInner s),
  cl ≔ Bf ↦ let s : BackState ≔ (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf) in
    innerTotal (BackFiber s) (f .fl Bf) (backwardInner s))

def fiberFibrancyFromFibTotal (A B : Type) (e : Eqv A B) (t : FibTotal11 A B e) : FibFiberFibrancy A B e ≔ (
  fr ≔ Af ↦ totalFibrant (ForwardFiber (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af)) (t .cr Af),
  fl ≔ Bf ↦ totalFibrant (BackFiber (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf)) (t .cl Bf))

def fibBisimFromFiberFibrancy (A B : Type) (e : Eqv A B) (f : FibFiberFibrancy A B e)
  : isBisim (isFibrant A) (isFibrant B) (FibIso A B e) ≔
  fibBisimFromTotal A B e (fibTotalFromFiberFibrancy A B e f)

def fiberFibrancyFromFibBisim (A B : Type) (e : Eqv A B)
  (t : isBisim (isFibrant A) (isFibrant B) (FibIso A B e)) : FibFiberFibrancy A B e ≔
  fiberFibrancyFromFibTotal A B e (fibTotalFromBisim A B e t)
