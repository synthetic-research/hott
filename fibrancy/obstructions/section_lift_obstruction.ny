import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../comparison/backward_specs"
import "../foundations/bridge_equivalence"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/split_sections"
import "../boundary/section_lifts"
import "../comparison/tower_lifts"
import "root_eta"

{` The pointwise output family has two-way lifts and a chosen section. `}
def DiscreteOutput : Family ≔ (
  base ≔ Unit,
  fibre ≔ s ↦ Pair Dim (a ↦ Unit))

def discrete_lifts : LiftOps (DiscreteOutput .base) (DiscreteOutput .fibre)
  ≔ (right ≔ s0 s1 s2 a ↦ (a, rel a), left ≔ s0 s1 s2 b ↦ (b, rel b))

def discrete_choose (s : DiscreteOutput .base) : DiscreteOutput .fibre s
  ≔ (zero., ())

{` Shapes with identical input equivalence and constant pointwise output. `}
def discrete_shape (X : Type) : SplitShape DiscreteOutput ≔ (
  A ≔ X,
  B ≔ X,
  e ≔ id_eqv X,
  O ≔ x ↦ Dim,
  Code ≔ x v ↦ Unit,
  state ≔ x ↦ (),
  rep ≔ x ↦ id_eqv (Pair Dim (a ↦ Unit)))

def collapse : Br Type Dim Unit ≔ Gel Dim Unit (a b ↦ Unit)

def source_shape : SplitShape DiscreteOutput ≔ discrete_shape Dim

def target_shape : SplitShape DiscreteOutput ≔ discrete_shape Unit

def collapse_shape
  : Br (SplitShape DiscreteOutput) source_shape target_shape
  ≔ rel discrete_shape collapse

def source_section : SplitValue DiscreteOutput source_shape ≔ (
  obs ≔ a ↦ a,
  wit ≔ a ↦ ())

{` Constructor induction on a dimension bridge is enough to extract
an outer equality, even though the input relation is not discrete. `}
def dim_bridge_eq (a b : Dim) (d : Br Dim a b) : eq Dim a b
  ≔ dim_bridge_elim (a b d ↦ eq Dim a b) (a ↦ rfl.) a b d

def no_zero_suc (p : eq Dim zero. (suc. zero.)) : Empty ≔
  let P : Dim → Type ≔ n ↦ match n [ zero. ↦ Unit | suc. k ↦ Empty ] in
  outer.tr Dim P zero. (suc. zero.) p ()

def no_split_right_lift
  (d : LiftOps ((SplitFamily DiscreteOutput) .base)
         ((SplitFamily DiscreteOutput) .fibre))
  : Empty
  ≔
  let w
    ≔ d .right source_shape target_shape collapse_shape source_section in
  let b ≔ w .fst .obs () in
  let u : collapse zero. () ≔ (ungel ≔ ()) in
  let v : collapse (suc. zero.) () ≔ (ungel ≔ ()) in
  let p ≔ dim_bridge_eq zero. b (w .snd .obs u) in
  let q ≔ dim_bridge_eq (suc. zero.) b (w .snd .obs v) in
  no_zero_suc
    (eq.cat Dim zero. b (suc. zero.) p (eq.inv Dim (suc. zero.) b q))

{` The same collapsing input defeats an ordinary section lift. `}
def collapse_section_shape (X : Type) : SectionShape DiscreteOutput ≔ (
  I ≔ X,
  state ≔ a ↦ ())

def no_section_right_lift
  (l : RightLiftAt (SectionFamily DiscreteOutput)
         (collapse_section_shape Dim) (collapse_section_shape Unit)
         (rel collapse_section_shape collapse))
  : Empty
  ≔
  let w ≔ l (a ↦ (a, ())) in
  let b ≔ w .fst () .fst in
  let u : collapse zero. () ≔ (ungel ≔ ()) in
  let v : collapse (suc. zero.) () ≔ (ungel ≔ ()) in
  let p ≔ dim_bridge_eq zero. b (w .snd u .fst) in
  let q ≔ dim_bridge_eq (suc. zero.) b (w .snd v .fst) in
  no_zero_suc
    (eq.cat Dim zero. b (suc. zero.) p (eq.inv Dim (suc. zero.) b q))
