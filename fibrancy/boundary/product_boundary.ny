import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"

def ProductFamily (G H : Family) : Family ≔ (
  base ≔ Pair (G .base) (s ↦ H .base),
  fibre ≔ s ↦ Pair (G .fibre (s .fst)) (x ↦ H .fibre (s .snd)))

def product_boundary_base (G H : Family)
  (r : BoundaryBase (ProductFamily G H))
  : (ProductFamily (boundary_family G) (boundary_family H)) .base
  ≔ (
  (s0 ≔ r .s0 .fst,
   s1 ≔ r .s1 .fst,
   s2 ≔ r .s2 .fst,
   z0 ≔ r .z0 .fst,
   z1 ≔ r .z1 .fst),
  (s0 ≔ r .s0 .snd,
   s1 ≔ r .s1 .snd,
   s2 ≔ r .s2 .snd,
   z0 ≔ r .z0 .snd,
   z1 ≔ r .z1 .snd))

def product_boundary_eqv (G H : Family)
  (r : BoundaryBase (ProductFamily G H))
  : Eqv
      ((ProductFamily (boundary_family G) (boundary_family H)) .fibre
         (product_boundary_base G H r))
      (BoundaryFibre (ProductFamily G H) r)
  ≔ (
  to ≔ z ↦ (z .fst, z .snd),
  fro ≔ z ↦ (z .fst, z .snd),
  fro_to ≔ z ↦ rfl.,
  to_fro ≔ z ↦ rfl.,
  to_fro_to ≔ z ↦ rfl.)

def product_boundary_rep (G H : Family)
  : Rep (boundary_family (ProductFamily G H))
      (ProductFamily (boundary_family G) (boundary_family H))
  ≔ (base ≔ product_boundary_base G H, fibre ≔ product_boundary_eqv G H)

def product_rep (G H K L : Family) (u : Rep G K) (v : Rep H L)
  : Rep (ProductFamily G H) (ProductFamily K L)
  ≔ (
  base ≔ s ↦ (u .base (s .fst), v .base (s .snd)),
  fibre ≔ s ↦
    sigma_eqv (K .fibre (u .base (s .fst))) (G .fibre (s .fst))
      (x ↦ L .fibre (v .base (s .snd))) (x ↦ H .fibre (s .snd))
      (u .fibre (s .fst)) (x ↦ v .fibre (s .snd)))

def product_rep_n (n : Dim) (G H : Family)
  : Rep (boundary_n n (ProductFamily G H))
      (ProductFamily (boundary_n n G) (boundary_n n H))
  ≔ match n [
| zero. ↦ rep_id (ProductFamily G H)
| suc. k ↦
    rep_compose (boundary_family (boundary_n k (ProductFamily G H)))
      (boundary_family (ProductFamily (boundary_n k G) (boundary_n k H)))
      (ProductFamily (boundary_family (boundary_n k G))
         (boundary_family (boundary_n k H)))
      (rep_boundary (boundary_n k (ProductFamily G H))
         (ProductFamily (boundary_n k G) (boundary_n k H))
         (product_rep_n k G H))
      (product_boundary_rep (boundary_n k G) (boundary_n k H))]

def product_fill_n (n : Dim) (G H : Family) (f : FillAt n G)
  (g : FillAt n H)
  : FillAt n (ProductFamily G H)
  ≔ pull_fill (boundary_n n (ProductFamily G H))
      (ProductFamily (boundary_n n G) (boundary_n n H))
      (product_rep_n n G H) (s ↦ (f (s .fst), g (s .snd)))
