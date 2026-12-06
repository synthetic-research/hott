import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/hereditary_inhabitance"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/product_boundary"
import "../boundary/section_lifts"
import "../boundary/fibrant_sigma"
import "../boundary/fibrant_slices"
import "../boundary/fibrant_domain"
import "forward"
import "comparison_tower"
import "observation_families"
import "forward_observation_lifts"

{` Identify the input of XXIII's existing forward observation representation with
the direct packed domain, by equality of the entire type maps. `}
def forward_package_domain_law (n : Dim)
  : eq ((boundary_n n ForwardSectionPackage) .base → Type)
      (s ↦ (forward_package_rep_n n .base s) .snd .snd .I)
      (DomainAt n ForwardSectionPackage (s ↦ s .snd .snd .I))
  ≔
  let A ≔ CompatibleSectionFamily in
  let C ≔ SectionFamily ForwardFamily in
  let D ≔ ProductFamily A C in
  let E ≔ ForwardSectionPackage in
  let I : C .base → Type ≔ s ↦ s .I in
  let X ≔ (boundary_n n E) .base in
  let Y ≔ (boundary_n n D) .base in
  let Z ≔ (boundary_n n C) .base in
  let g : X → Y ≔ s ↦ product_rep_n n A D .base s .snd in
  let h : Y → Z ≔ s ↦ product_rep_n n A C .base s .snd in
  let U : X → Type
    ≔ s ↦ (section_rep_n n ForwardFamily .base (h (g s))) .I in
  let V : X → Type ≔ s ↦ DomainAt n C I (h (g s)) in
  let W : X → Type ≔ s ↦ DomainAt n D (t ↦ I (t .snd)) (g s) in
  let T : X → Type ≔ DomainAt n E (s ↦ s .snd .snd .I) in
  eq.cat (X → Type) U V T
    (outer.ap (Z → Type) (X → Type) (F s ↦ F (h (g s)))
       (s ↦ (section_rep_n n ForwardFamily .base s) .I) (DomainAt n C I)
       (section_domain_n n ForwardFamily))
    (eq.cat (X → Type) V W T
       (outer.ap (Y → Type) (X → Type) (F s ↦ F (g s))
          (s ↦ DomainAt n C I (h s)) (DomainAt n D (t ↦ I (t .snd)))
          (product_domain_right_n n A C I))
       (product_domain_right_n n A D (t ↦ I (t .snd))))

def forward_input_domain_law (n : Dim)
  : eq ((boundary_n n ForwardObservationFamily) .base → Type)
      (ForwardObservationInput n)
      (DomainAt n ForwardObservationFamily ForwardChildInput)
  ≔
  let G ≔ ForwardObservationFamily in
  let H ≔ ForwardSectionPackage in
  let I : H .base → Type ≔ s ↦ s .snd .snd .I in
  let X ≔ (boundary_n n G) .base in
  let Y ≔ (boundary_n n H) .base in
  let m : X → Y ≔ rep_n n G H forward_section_rep .base in
  let J : X → Type ≔ s ↦ DomainAt n H I (m s) in
  eq.cat (X → Type) (ForwardObservationInput n) J
    (DomainAt n G ForwardChildInput)
    (outer.ap (Y → Type) (X → Type) (F s ↦ F (m s))
       (s ↦ (forward_package_rep_n n .base s) .snd .snd .I)
       (DomainAt n H I) (forward_package_domain_law n))
    (domain_rep_n n G H forward_section_rep I)

def child_input_fibrant (r : ForwardBoundary)
  : isFibrant (ForwardChildInput r)
  ≔ fibrant_pair (r .s0 .B) (r .s1 .B) (r .z0 .fst) (r .z1 .fst)

def forward_observation_input_fibrant (n : Dim)
  : (s : (boundary_n n ForwardObservationFamily) .base)
    → isFibrant (ForwardObservationInput n s)
  ≔
  let X ≔ (boundary_n n ForwardObservationFamily) .base in
  let D ≔ DomainAt n ForwardObservationFamily ForwardChildInput in
  outer.tr (X → Type) (F ↦ (s : X) → isFibrant (F s)) D
    (ForwardObservationInput n)
    (eq.inv (X → Type) (ForwardObservationInput n) D
       (forward_input_domain_law n))
    (domain_fibrant_n n ForwardObservationFamily ForwardChildInput
       child_input_fibrant)

def forward_source_slice_hereditary (n : Dim)
  (s0 s1 : (boundary_n n ForwardObservationFamily) .base)
  (s2 : Br ((boundary_n n ForwardObservationFamily) .base) s0 s1)
  (b : ForwardObservationInput n s1)
  : Hereditary
      (SourceInput (ForwardObservationInput n s0)
         (ForwardObservationInput n s1)
         (rel (ForwardObservationInput n) s2) b)
  ≔ slice_hereditary
      (A ≔ ForwardObservationInput n s0,
       B ≔ ForwardObservationInput n s1,
       R ≔ rel (ForwardObservationInput n) s2,
       Af ≔ forward_observation_input_fibrant n s0,
       Bf ≔ forward_observation_input_fibrant n s1,
       Rf ≔ rel (forward_observation_input_fibrant n) s2,
       b ≔ b)

def forward_target_slice_hereditary (n : Dim)
  (s0 s1 : (boundary_n n ForwardObservationFamily) .base)
  (s2 : Br ((boundary_n n ForwardObservationFamily) .base) s0 s1)
  (a : ForwardObservationInput n s0)
  : Hereditary
      (TargetInput (ForwardObservationInput n s0)
         (ForwardObservationInput n s1)
         (rel (ForwardObservationInput n) s2) a)
  ≔ target_slice_hereditary
      (A ≔ ForwardObservationInput n s0,
       B ≔ ForwardObservationInput n s1,
       R ≔ rel (ForwardObservationInput n) s2,
       Af ≔ forward_observation_input_fibrant n s0,
       Bf ≔ forward_observation_input_fibrant n s1,
       Rf ≔ rel (forward_observation_input_fibrant n) s2,
       a ≔ a)
