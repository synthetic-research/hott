import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "compatible_sections"
import "weak_compatible_sections"

{` A closed presentation consists of a section and a representation of
every relative fibre by another state of the same presentation. The
higher action of this representation is retained in the interface. `}
def ClosedPresentation (S : Type) (F : S → Type) : Type ≔ codata [
| p .choose : (s : S) → F s
| p .next.p
  : (s0 : S.0) (s1 : S.1) (s2 : S.2 s0 s1) (x0 : F.0 s0) (x1 : F.1 s1)
    → Pair S.0 (s ↦ Eqv (F.0 s) (F.2 s2 x0 x1)) ]

def hereditary_presented_over (S : Type) (F : S → Type)
  (p : ClosedPresentation S F) (s : S) (X : Type) (e : Eqv (F s) X)
  : Hereditary X
  ≔ [
| .centre ↦ e .to (p .choose s)
| .id.p ↦ x0 x1 ↦
    let u ≔ e.0 .fro x0 in
    let v ≔ e.1 .fro x1 in
    let k ≔ p.2 .next s.0 s.1 s.2 u v in
    hereditary_presented_over S.0 F.0 p.0 (k .fst) (X.2 x0 x1)
      (compose_eqv (F.0 (k .fst)) (F.2 s.2 u v) (X.2 x0 x1) (k .snd)
         (bridge_equiv (F.0 s.0) (F.1 s.1) (F.2 s.2) X.0 X.1 X.2 e.0 e.1
            e.2 x0 x1))]

def hereditary_presented (S : Type) (F : S → Type)
  (p : ClosedPresentation S F) (s : S)
  : Hereditary (F s)
  ≔ hereditary_presented_over S F p s (F s) (id_eqv (F s))

def compatible_section_presentation
  : ClosedPresentation SectionSpec CompatibleSection
  ≔ [
| .choose ↦ selected_compatible_section
| .next.p ↦ s0 s1 s2 u v ↦ (
    bridge_spec s0 s1 s2 u v,
    compatible_section_bridge_eqv s0 s1 s2 u v)]

def weak_presentation
  : ClosedPresentation WeakSectionSpec WeakCompatibleSection
  ≔ [
| .choose ↦ choose_compatible_section
| .next.p ↦ s0 s1 s2 u v ↦ (
    weak_bridge_spec s0 s1 s2 u v,
    weak_bridge_eqv s0 s1 s2 u v)]

def presented_compatible_section (s : SectionSpec)
  : Hereditary (CompatibleSection s)
  ≔ hereditary_presented SectionSpec CompatibleSection
      compatible_section_presentation s

def presented_weak (s : WeakSectionSpec)
  : Hereditary (WeakCompatibleSection s)
  ≔ hereditary_presented WeakSectionSpec WeakCompatibleSection
      weak_presentation s
