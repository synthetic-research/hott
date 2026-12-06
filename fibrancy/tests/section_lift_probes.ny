import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../boundary/uniform_selection"
import "../boundary/section_lifts"
import "../obstructions/root_eta"
import "../obstructions/section_lift_obstruction"
import "../foundations/inner_contraction"
import "../boundary/hereditary_inhabitance"
import "../boundary/boundary_tower"
import "../comparison/backward_specs"
import "../comparison/forward"
import "../comparison/inner_criterion"
import "../comparison/forward_observation_lifts"
import "../examples/lift_presentation_examples"

{` A nondegenerate graph relation between distinct input types. Both
input slices are contractible, and no target section is prescribed. `}
def DimPair : Type ≔ Pair Dim (a ↦ Unit)

def dim_pair_eqv : Eqv Dim DimPair ≔ (
  to ≔ a ↦ (a, ()),
  fro ≔ b ↦ b .fst,
  fro_to ≔ a ↦ rfl.,
  to_fro ≔ b ↦ rfl.,
  to_fro_to ≔ a ↦ rfl.)

def pair_graph : Br Type Dim DimPair
  ≔ Gel Dim DimPair (a b ↦ eq DimPair (a, ()) b)

def pair_source_contr (b : DimPair)
  : Contr (SourceInput Dim DimPair pair_graph b)
  ≔ retract_contr (Fibre Dim DimPair (dim_pair_eqv .to) b)
      (SourceInput Dim DimPair pair_graph b)
      (z ↦ (z .fst, (ungel ≔ z .snd))) (z ↦ (z .fst, z .snd .ungel))
      (z ↦ rfl.) (eqv_fibre Dim DimPair dim_pair_eqv b)

def pair_target_path (a : Dim) (b : DimPair) (p : eq DimPair (a, ()) b)
  : eq (TargetInput Dim DimPair pair_graph a) (b, (ungel ≔ p))
      ((a, ()), (ungel ≔ rfl.))
  ≔ match p [ rfl. ↦ rfl. ]

def pair_target_contr (a : Dim)
  : Contr (TargetInput Dim DimPair pair_graph a)
  ≔ (
  centre ≔ ((a, ()), (ungel ≔ rfl.)),
  contract ≔ z ↦ pair_target_path a (z .fst) (z .snd .ungel))

def dim_section_shape (X : Type) : SectionShape DiscreteOutput ≔ (
  I ≔ X,
  state ≔ a ↦ ())

def dim_section (a : Dim) : DiscreteOutput .fibre () ≔ (suc. a, ())

def pair_right
  : RightLiftAt (SectionFamily DiscreteOutput) (dim_section_shape Dim)
      (dim_section_shape DimPair) (rel dim_section_shape pair_graph)
  ≔ section_right DiscreteOutput discrete_lifts (dim_section_shape Dim)
      (dim_section_shape DimPair) (rel dim_section_shape pair_graph)
      pair_source_contr

def pair_left
  : LeftLiftAt (SectionFamily DiscreteOutput) (dim_section_shape Dim)
      (dim_section_shape DimPair) (rel dim_section_shape pair_graph)
  ≔ section_left DiscreteOutput discrete_lifts (dim_section_shape Dim)
      (dim_section_shape DimPair) (rel dim_section_shape pair_graph)
      pair_target_contr

def pair_right_value_law (a : Dim)
  : eq DimPair (pair_right dim_section .fst (a, ())) (suc. a, ())
  ≔ rfl.

def pair_left_value_law (a : Dim)
  : eq DimPair (pair_left (b ↦ dim_section (b .fst)) .fst a) (suc. a, ())
  ≔ rfl.

{` The contractible slice hypothesis is usable on the actual forward
observation family, not merely on a toy section. Here all input types are Unit. `}
def unit_hereditary : Hereditary Unit
  ≔ hereditary_from_contr Unit (centre ≔ (), contract ≔ a ↦ rfl.)

def unit_forward_state : ForwardState ≔ (
  A ≔ Unit,
  B ≔ Unit,
  e ≔ id_eqv Unit,
  Af ≔ fibrant_from_hereditary Unit unit_hereditary)

def unit_relative : ForwardBoundary ≔ (
  s0 ≔ unit_forward_state,
  s1 ≔ unit_forward_state,
  s2 ≔ rel unit_forward_state,
  z0 ≔ forward_centre unit_forward_state,
  z1 ≔ forward_centre unit_forward_state)

def unit_observations_source : ForwardObservations unit_relative
  ≔ forward_observations unit_relative
      (fill_forward_boundary unit_relative)

def unit_input_source (b : ForwardObservationInput zero. unit_relative)
  : Contr
      (SourceInput (ForwardObservationInput zero. unit_relative)
         (ForwardObservationInput zero. unit_relative)
         (rel (ForwardObservationInput zero.) (rel unit_relative)) b)
  ≔ (centre ≔ (((), ()), ((), ())), contract ≔ u ↦ rfl.)

def unit_input_target (a : ForwardObservationInput zero. unit_relative)
  : Contr
      (TargetInput (ForwardObservationInput zero. unit_relative)
         (ForwardObservationInput zero. unit_relative)
         (rel (ForwardObservationInput zero.) (rel unit_relative)) a)
  ≔ (centre ≔ (((), ()), ((), ())), contract ≔ u ↦ rfl.)

def unit_observations_right
  : Pair (ForwardObservations unit_relative)
      (b ↦
       Br ForwardObservations (rel unit_relative) unit_observations_source
         b)
  ≔ forward_observation_right_n zero. forward_lifts0 unit_relative
      unit_relative (rel unit_relative) unit_input_source
      unit_observations_source

def unit_observations_left
  : Pair (ForwardObservations unit_relative)
      (a ↦
       Br ForwardObservations (rel unit_relative) a
         unit_observations_source)
  ≔ forward_observation_left_n zero. forward_lifts0 unit_relative
      unit_relative (rel unit_relative) unit_input_target
      unit_observations_source
