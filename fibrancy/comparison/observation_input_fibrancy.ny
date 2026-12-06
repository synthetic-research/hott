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

{` Identify the input of XXIII's existing Step representation with
the direct packed domain, by equality of the entire type maps. `}
def forward_package_domain_law (n : Dim)
  : eq ((boundary_n n ForwardSectionPackage) .base → Type)
      (s ↦ (forward_package_rep_n n .base s) .snd .snd .I)
      (domain_n n ForwardSectionPackage (s ↦ s .snd .snd .I))
  ≔
  let A ≔ ActualFamily in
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
  let V : X → Type ≔ s ↦ domain_n n C I (h (g s)) in
  let W : X → Type ≔ s ↦ domain_n n D (t ↦ I (t .snd)) (g s) in
  let T : X → Type ≔ domain_n n E (s ↦ s .snd .snd .I) in
  eq.cat (X → Type) U V T
    (outer.ap (Z → Type) (X → Type) (F s ↦ F (h (g s)))
       (s ↦ (section_rep_n n ForwardFamily .base s) .I) (domain_n n C I)
       (section_domain_n n ForwardFamily))
    (eq.cat (X → Type) V W T
       (outer.ap (Y → Type) (X → Type) (F s ↦ F (g s))
          (s ↦ domain_n n C I (h s)) (domain_n n D (t ↦ I (t .snd)))
          (product_domain_right_n n A C I))
       (product_domain_right_n n A D (t ↦ I (t .snd))))

def forward_input_domain_law (n : Dim)
  : eq ((boundary_n n ForwardStepFamily) .base → Type)
      (forward_step_input n) (domain_n n ForwardStepFamily ChildInput)
  ≔
  let G ≔ ForwardStepFamily in
  let H ≔ ForwardSectionPackage in
  let I : H .base → Type ≔ s ↦ s .snd .snd .I in
  let X ≔ (boundary_n n G) .base in
  let Y ≔ (boundary_n n H) .base in
  let m : X → Y ≔ rep_n n G H forward_section_rep .base in
  let J : X → Type ≔ s ↦ domain_n n H I (m s) in
  eq.cat (X → Type) (forward_step_input n) J (domain_n n G ChildInput)
    (outer.ap (Y → Type) (X → Type) (F s ↦ F (m s))
       (s ↦ (forward_package_rep_n n .base s) .snd .snd .I)
       (domain_n n H I) (forward_package_domain_law n))
    (domain_rep_n n G H forward_section_rep I)

def child_input_fibrant (r : RelativeState) : isFibrant (ChildInput r)
  ≔ fibrant_pair (r .s0 .B) (r .s1 .B) (r .z0 .fst) (r .z1 .fst)

def forward_step_input_fibrant (n : Dim)
  : (s : (boundary_n n ForwardStepFamily) .base)
    → isFibrant (forward_step_input n s)
  ≔
  let X ≔ (boundary_n n ForwardStepFamily) .base in
  let D ≔ domain_n n ForwardStepFamily ChildInput in
  outer.tr (X → Type) (F ↦ (s : X) → isFibrant (F s)) D
    (forward_step_input n)
    (eq.inv (X → Type) (forward_step_input n) D
       (forward_input_domain_law n))
    (domain_fibrant_n n ForwardStepFamily ChildInput child_input_fibrant)

def forward_source_slice_total (n : Dim)
  (s0 s1 : (boundary_n n ForwardStepFamily) .base)
  (s2 : Br ((boundary_n n ForwardStepFamily) .base) s0 s1)
  (b : forward_step_input n s1)
  : Total
      (SourceInput (forward_step_input n s0) (forward_step_input n s1)
         (rel (forward_step_input n) s2) b)
  ≔ slice_total
      (A ≔ forward_step_input n s0,
       B ≔ forward_step_input n s1,
       R ≔ rel (forward_step_input n) s2,
       Af ≔ forward_step_input_fibrant n s0,
       Bf ≔ forward_step_input_fibrant n s1,
       Rf ≔ rel (forward_step_input_fibrant n) s2,
       b ≔ b)

def forward_target_slice_total (n : Dim)
  (s0 s1 : (boundary_n n ForwardStepFamily) .base)
  (s2 : Br ((boundary_n n ForwardStepFamily) .base) s0 s1)
  (a : forward_step_input n s0)
  : Total
      (TargetInput (forward_step_input n s0) (forward_step_input n s1)
         (rel (forward_step_input n) s2) a)
  ≔ target_slice_total
      (A ≔ forward_step_input n s0,
       B ≔ forward_step_input n s1,
       R ≔ rel (forward_step_input n) s2,
       Af ≔ forward_step_input_fibrant n s0,
       Bf ≔ forward_step_input_fibrant n s1,
       Rf ≔ rel (forward_step_input_fibrant n) s2,
       a ≔ a)
