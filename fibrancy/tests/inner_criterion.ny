import "bridge_iso"
import "back_transfer"
import "outer_criterion"
import "outer_fragment"
import "local"
import "contraction"
import "transfer"
import "uniform_local"
import "total_criterion"
import "fibre_step"
import "backward_step"
import "inner_contract"

{` The prior arbitrary-boundary constructions provide inner contractions
   of the entire comparison fibres, not only local observation packages. `}
def forwardCentre (s : ForwardState) : ForwardFibre s ≔
  (transfer (s .A) (s .B) (s .e) (s .Af), transferCompare (s .A) (s .B) (s .e) (s .Af))

def forwardInner (s : ForwardState) : InnerContr (ForwardFibre s) ≔ (
  centre ≔ forwardCentre s,
  contract ≔ z ↦ canonical (s0 ≔ s, s1 ≔ s, s2 ≔ rel s, z0 ≔ z, z1 ≔ forwardCentre s))

def backwardCentre (s : BackState) : BackFibre s ≔
  (backTransfer (s .A) (s .B) (s .e) (s .Bf), backCompare (s .A) (s .B) (s .e) (s .Bf))

def backwardInner (s : BackState) : InnerContr (BackFibre s) ≔ (
  centre ≔ backwardCentre s,
  contract ≔ z ↦ backCanonical (s0 ≔ s, s1 ≔ s, s2 ≔ rel s, z0 ≔ z, z1 ≔ backwardCentre s))

{` The exact alternative to Total11 for these special fibres. `}
def FibFibreFibrancy (A B : Type) (e : Eqv A B) : Type ≔ sig (
  fr : (Af : isFibrant A) → isFibrant (ForwardFibre (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af)),
  fl : (Bf : isFibrant B) → isFibrant (BackFibre (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf)))

def fibTotalFromFibreFibrancy (A B : Type) (e : Eqv A B) (f : FibFibreFibrancy A B e) : FibTotal11 A B e ≔ (
  cr ≔ Af ↦ let s : ForwardState ≔ (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af) in
    innerTotal (ForwardFibre s) (f .fr Af) (forwardInner s),
  cl ≔ Bf ↦ let s : BackState ≔ (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf) in
    innerTotal (BackFibre s) (f .fl Bf) (backwardInner s))

def fibreFibrancyFromFibTotal (A B : Type) (e : Eqv A B) (t : FibTotal11 A B e) : FibFibreFibrancy A B e ≔ (
  fr ≔ Af ↦ totalFibrant (ForwardFibre (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af)) (t .cr Af),
  fl ≔ Bf ↦ totalFibrant (BackFibre (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf)) (t .cl Bf))

def fibBisimFromFibreFibrancy (A B : Type) (e : Eqv A B) (f : FibFibreFibrancy A B e)
  : isBisim (isFibrant A) (isFibrant B) (FibIso A B e) ≔
  fibBisimFromTotal A B e (fibTotalFromFibreFibrancy A B e f)

def fibreFibrancyFromFibBisim (A B : Type) (e : Eqv A B)
  (t : isBisim (isFibrant A) (isFibrant B) (FibIso A B e)) : FibFibreFibrancy A B e ≔
  fibreFibrancyFromFibTotal A B e (fibTotalFromBisim A B e t)
