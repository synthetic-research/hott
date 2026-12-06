import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "hereditary_inhabitance"

{` Contractibility is an internal hereditary-inhabitance criterion. The
contraction itself, not a finite list of its higher actions, is carried
through each recursive boundary. `}
def hereditary_from_contr (A : Type) (c : Contr A) : Hereditary A ≔ [
| .centre ↦ c .centre
| .id.p ↦ x y ↦
    hereditary_from_contr (A.2 x y)
      (contr_bridge A.0 A.1 A.2 c.0 c.1 c.2 x y)]

def ContractibleFamily : Type ≔ sig (
  base : Type,
  fibre : base → Type,
  contraction : (x : base) → Contr (fibre x) )

def Cell (A : Type) : Type ≔ sig ( lo : A, hi : A, mid : Br A lo hi )

def CellFibre (A : Type) (P : A → Type) (x : Cell A) : Type
  ≔ Pair (P (x .lo)) (u ↦ Pair (P (x .hi)) (v ↦ rel P (x .mid) u v))

def cell_contr (A : Type) (P : A → Type) (c : (x : A) → Contr (P x))
  (x : Cell A)
  : Contr (CellFibre A P x)
  ≔
  let U ≔ P (x .lo) in
  let V ≔ P (x .hi) in
  let R ≔ rel P (x .mid) in
  let c0 ≔ c (x .lo) in
  let c1 ≔ c (x .hi) in
  let c2 ≔ rel c (x .mid) in
  sigma_contr U (u ↦ Pair V (v ↦ R u v)) c0
    (u ↦ sigma_contr V (v ↦ R u v) c1 (v ↦ contr_bridge U V R c0 c1 c2 u v))

def pack_family (F : ContractibleFamily) : ContractibleFamily ≔ (
  base ≔ Cell (F .base),
  fibre ≔ CellFibre (F .base) (F .fibre),
  contraction ≔ cell_contr (F .base) (F .fibre) (F .contraction))

def Dim : Type ≔ data [ zero. | suc. (n : Dim) ]

def pack_family_n (n : Dim) (F : ContractibleFamily) : ContractibleFamily
  ≔ match n [ zero. ↦ F | suc. k ↦ pack_family (pack_family_n k F) ]

def Section (F : ContractibleFamily) : Type ≔ (x : F .base) → F .fibre x

def pack_section (F : ContractibleFamily) (s : Section F)
  : Section (pack_family F)
  ≔ x ↦ (s (x .lo), (s (x .hi), rel s (x .mid)))

def pack_section_n (n : Dim) (F : ContractibleFamily) (s : Section F)
  : Section (pack_family_n n F)
  ≔ match n [
| zero. ↦ s
| suc. k ↦ pack_section (pack_family_n k F) (pack_section_n k F s)]

def section_path (F : ContractibleFamily) (s t : Section F) (x : F .base)
  : eq (F .fibre x) (s x) (t x)
  ≔
  let c ≔ F .contraction x in
  eq.cat (F .fibre x) (s x) (c .centre) (t x) (c .contract (s x))
    (eq.inv (F .fibre x) (t x) (c .centre) (c .contract (t x)))

def packed_section_path (n : Dim) (F : ContractibleFamily)
  (s t : Section F) (x : (pack_family_n n F) .base)
  : eq ((pack_family_n n F) .fibre x) (pack_section_n n F s x)
      (pack_section_n n F t x)
  ≔ section_path (pack_family_n n F) (pack_section_n n F s)
      (pack_section_n n F t) x

def packed_hereditary (n : Dim) (F : ContractibleFamily)
  (x : (pack_family_n n F) .base)
  : Hereditary ((pack_family_n n F) .fibre x)
  ≔ hereditary_from_contr ((pack_family_n n F) .fibre x)
      ((pack_family_n n F) .contraction x)

{` Required sections may be indexed by a different source, e.g. B data
mapped to the fixed A boundary by an inverse equivalence. `}
def CellAt (n : Dim) (A : Type) : Type ≔ match n [
| zero. ↦ A
| suc. k ↦ Cell (CellAt k A)]

def cell_map (A B : Type) (f : A → B) (x : Cell A) : Cell B ≔ (
  lo ≔ f (x .lo),
  hi ≔ f (x .hi),
  mid ≔ rel f (x .mid))

def pack_base_n (n : Dim) (A : Type) (F : ContractibleFamily)
  (f : A → F .base)
  : CellAt n A → (pack_family_n n F) .base
  ≔ match n [
| zero. ↦ f
| suc. k ↦
    cell_map (CellAt k A) ((pack_family_n k F) .base) (pack_base_n k A F f)]

def pack_over_n (n : Dim) (A : Type) (F : ContractibleFamily)
  (f : A → F .base) (s : (x : A) → F .fibre (f x)) (x : CellAt n A)
  : (pack_family_n n F) .fibre (pack_base_n n A F f x)
  ≔ match n [
| zero. ↦ s x
| suc. k ↦
    let g ≔ pack_over_n k A F f s in
    (g (x .lo), (g (x .hi), rel g (x .mid)))]

def packed_over_path (n : Dim) (A : Type) (F : ContractibleFamily)
  (f : A → F .base) (s : (x : A) → F .fibre (f x)) (t : Section F)
  (x : CellAt n A)
  : eq ((pack_family_n n F) .fibre (pack_base_n n A F f x))
      (pack_over_n n A F f s x)
      (pack_section_n n F t (pack_base_n n A F f x))
  ≔
  let y ≔ pack_base_n n A F f x in
  let D ≔ (pack_family_n n F) .fibre y in
  let c ≔ (pack_family_n n F) .contraction y in
  let u ≔ pack_over_n n A F f s x in
  let v ≔ pack_section_n n F t y in
  eq.cat D u (c .centre) v (c .contract u)
    (eq.inv D v (c .centre) (c .contract v))
