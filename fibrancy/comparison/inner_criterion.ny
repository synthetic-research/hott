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
  forward_transfer (s .A) (s .B) (s .e) (s .Af),
  forward_comparison (s .A) (s .B) (s .e) (s .Af))

def forward_inner (s : ForwardState) : InnerContr (ForwardFibre s) ≔ (
  centre ≔ forward_centre s,
  contract ≔ z ↦
    fill_forward_boundary
      (s0 ≔ s, s1 ≔ s, s2 ≔ rel s, z0 ≔ z, z1 ≔ forward_centre s))

def backward_centre (s : BackwardState) : BackwardFibre s ≔ (
  backward_transfer (s .A) (s .B) (s .e) (s .Bf),
  backward_comparison (s .A) (s .B) (s .e) (s .Bf))

def backward_inner (s : BackwardState) : InnerContr (BackwardFibre s) ≔ (
  centre ≔ backward_centre s,
  contract ≔ z ↦
    fill_backward_boundary
      (s0 ≔ s, s1 ≔ s, s2 ≔ rel s, z0 ≔ z, z1 ≔ backward_centre s))

{` The exact alternative to Hereditary11 for these special fibres. `}
def ComparisonFibreFibrancy (A B : Type) (e : Eqv A B) : Type ≔ sig (
  fr : (Af : isFibrant A)
       → isFibrant (ForwardFibre (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af)),
  fl : (Bf : isFibrant B)
       → isFibrant (BackwardFibre (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf)) )

def comparison_hereditary11_from_fibre_fibrancy (A B : Type) (e : Eqv A B)
  (f : ComparisonFibreFibrancy A B e)
  : ComparisonHereditary11 A B e
  ≔ (
  cr ≔ Af ↦
    let s : ForwardState ≔ (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af) in
    hereditary_from_inner_contr (ForwardFibre s) (f .fr Af)
      (forward_inner s),
  cl ≔ Bf ↦
    let s : BackwardState ≔ (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf) in
    hereditary_from_inner_contr (BackwardFibre s) (f .fl Bf)
      (backward_inner s))

def fibre_fibrancy_from_comparison_hereditary11 (A B : Type) (e : Eqv A B)
  (t : ComparisonHereditary11 A B e)
  : ComparisonFibreFibrancy A B e
  ≔ (
  fr ≔ Af ↦
    fibrant_from_hereditary (ForwardFibre (A ≔ A, B ≔ B, e ≔ e, Af ≔ Af))
      (t .cr Af),
  fl ≔ Bf ↦
    fibrant_from_hereditary (BackwardFibre (A ≔ A, B ≔ B, e ≔ e, Bf ≔ Bf))
      (t .cl Bf))

def comparison_bisim_from_fibre_fibrancy (A B : Type) (e : Eqv A B)
  (f : ComparisonFibreFibrancy A B e)
  : isBisim (isFibrant A) (isFibrant B) (FibrancyComparison A B e)
  ≔ comparison_bisim_from_hereditary11 A B e
      (comparison_hereditary11_from_fibre_fibrancy A B e f)

def fibre_fibrancy_from_comparison_bisim (A B : Type) (e : Eqv A B)
  (t : isBisim (isFibrant A) (isFibrant B) (FibrancyComparison A B e))
  : ComparisonFibreFibrancy A B e
  ≔ fibre_fibrancy_from_comparison_hereditary11 A B e
      (comparison_hereditary11_from_bisim A B e t)
