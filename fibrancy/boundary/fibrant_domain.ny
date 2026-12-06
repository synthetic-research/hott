import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "uniform_selection"
import "boundary_tower"
import "boundary_rep"
import "product_boundary"
import "section_lifts"
import "fibrant_sigma"

{` The complete input type of a section after packing n prescribed
boundary axes. Witnesses in the base are not replaced. `}
def PackedDomain (G : Family) (I : G .base → Type) : BoundaryBase G → Type
  ≔ r ↦ Inputs (I (r .s0)) (I (r .s1)) (rel I (r .s2))

def DomainAt (n : Dim) (G : Family) (I : G .base → Type)
  : (boundary_n n G) .base → Type
  ≔ match n [
| zero. ↦ I
| suc. k ↦ PackedDomain (boundary_n k G) (DomainAt k G I)]

def domain_fibrant_n (n : Dim) (G : Family) (I : G .base → Type)
  (f : (s : G .base) → isFibrant (I s)) (r : (boundary_n n G) .base)
  : isFibrant (DomainAt n G I r)
  ≔ match n [
| zero. ↦ f r
| suc. k ↦
    let J ≔ DomainAt k G I in
    let g ≔ domain_fibrant_n k G I f in
    fibrant_inputs (J (r .s0)) (J (r .s1)) (rel J (r .s2)) (g (r .s0))
      (g (r .s1)) (rel g (r .s2))]

{` Naturality of the packed input under a full fibre representation.
The proof uses equality of complete type maps, not function extensionality. `}
def domain_rep_n (n : Dim) (G H : Family) (u : Rep G H)
  (I : H .base → Type)
  : eq ((boundary_n n G) .base → Type)
      (s ↦ DomainAt n H I (rep_n n G H u .base s))
      (DomainAt n G (s ↦ I (u .base s)))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let K ≔ boundary_n k G in
    outer.ap (K .base → Type) (BoundaryBase K → Type) (PackedDomain K)
      (s ↦ DomainAt k H I (rep_n k G H u .base s))
      (DomainAt k G (s ↦ I (u .base s))) (domain_rep_n k G H u I)]

def section_domain_n (n : Dim) (G : Family)
  : eq ((boundary_n n (SectionFamily G)) .base → Type)
      (s ↦ (section_rep_n n G .base s) .I)
      (DomainAt n (SectionFamily G) (s ↦ s .I))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let H ≔ boundary_n k (SectionFamily G) in
    outer.ap (H .base → Type) (BoundaryBase H → Type) (PackedDomain H)
      (s ↦ (section_rep_n k G .base s) .I)
      (DomainAt k (SectionFamily G) (s ↦ s .I)) (section_domain_n k G)]

def product_domain_right_n (n : Dim) (G H : Family) (I : H .base → Type)
  : eq ((boundary_n n (ProductFamily G H)) .base → Type)
      (s ↦ DomainAt n H I (product_rep_n n G H .base s .snd))
      (DomainAt n (ProductFamily G H) (s ↦ I (s .snd)))
  ≔ match n [
| zero. ↦ rfl.
| suc. k ↦
    let K ≔ boundary_n k (ProductFamily G H) in
    outer.ap (K .base → Type) (BoundaryBase K → Type) (PackedDomain K)
      (s ↦ DomainAt k H I (product_rep_n k G H .base s .snd))
      (DomainAt k (ProductFamily G H) (s ↦ I (s .snd)))
      (product_domain_right_n k G H I)]
