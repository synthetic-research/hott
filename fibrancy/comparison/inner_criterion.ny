import "../foundations/bridge_equivalence"
import "backward_transfer"
import "outer_criterion"
import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "hereditary_criterion"
import "forward"
import "backward"
import "../foundations/inner_contraction"

{` The prior arbitrary-boundary constructions provide inner contractions
of the entire comparison fibres, not only local observation packages. `}
def forward_centre (s : ForwardState) : ForwardFibre s ≔ (
  transfer (s .A) (s .B) (s .e) (s .Af),
  transfer_compare (s .A) (s .B) (s .e) (s .Af))

def forward_inner (s : ForwardState) : InnerContr (ForwardFibre s) ≔ (
  centre ≔ forward_centre s,
  contract ≔ z ↦
    canonical (s0 ≔ s, s1 ≔ s, s2 ≔ rel s, z0 ≔ z, z1 ≔ forward_centre s))

def backward_centre (s : BackState) : BackFibre s ≔ (
  back_transfer (s .A) (s .B) (s .e) (s .Bf),
  back_compare (s .A) (s .B) (s .e) (s .Bf))

def backward_inner (s : BackState) : InnerContr (BackFibre s) ≔ (
  centre ≔ backward_centre s,
  contract ≔ z ↦
    back_canonical
      (s0 ≔ s, s1 ≔ s, s2 ≔ rel s, z0 ≔ z, z1 ≔ backward_centre s))

{` The exact alternative to Total11 for these special fibres. `}
def FibFibreFibrancy (A B : Type) (e : Eqv A B) : Type ≔ sig (
  fr : (Af : isFibrant A)
       → isFibrant (ForwardFibre (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af)),
  fl : (Bf : isFibrant B)
       → isFibrant (BackFibre (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf)) )

def fib_total_from_fibre_fibrancy (A B : Type) (e : Eqv A B)
  (f : FibFibreFibrancy A B e)
  : FibTotal11 A B e
  ≔ (
  cr ≔ Af ↦
    let s : ForwardState ≔ (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af) in
    inner_total (ForwardFibre s) (f .fr Af) (forward_inner s),
  cl ≔ Bf ↦
    let s : BackState ≔ (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf) in
    inner_total (BackFibre s) (f .fl Bf) (backward_inner s))

def fibre_fibrancy_from_fib_total (A B : Type) (e : Eqv A B)
  (t : FibTotal11 A B e)
  : FibFibreFibrancy A B e
  ≔ (
  fr ≔ Af ↦
    total_fibrant (ForwardFibre (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af)) (t .cr Af),
  fl ≔ Bf ↦
    total_fibrant (BackFibre (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf)) (t .cl Bf))

def fib_bisim_from_fibre_fibrancy (A B : Type) (e : Eqv A B)
  (f : FibFibreFibrancy A B e)
  : isBisim (isFibrant A) (isFibrant B) (FibIso A B e)
  ≔ fib_bisim_from_total A B e (fib_total_from_fibre_fibrancy A B e f)

def fibre_fibrancy_from_fib_bisim (A B : Type) (e : Eqv A B)
  (t : isBisim (isFibrant A) (isFibrant B) (FibIso A B e))
  : FibFibreFibrancy A B e
  ≔ fibre_fibrancy_from_fib_total A B e (fib_total_from_bisim A B e t)
