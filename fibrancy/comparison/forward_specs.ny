import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "observations"
import "../boundary/compatible_sections"

def forward_right_spec (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1)
  : SectionSpec
  ≔ (
  A ≔ A0,
  B ≔ B0,
  e ≔ e0,
  O ≔ b ↦ Pair B1 (y ↦ B2 b y),
  Code ≔ a z ↦
    Pair (eq B1 (e1 .to (Af2 .trr a)) (z .fst))
      (p ↦
       eqd B1 (y ↦ B2 (e0 .to a) y) (e1 .to (Af2 .trr a)) (z .fst) p
         (e2 .to (Af2 .liftr a)) (z .snd)),
  c ≔ a ↦ local_right A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 a,
  selected ≔ b ↦ (
    (rel forward_transfer A2 B2 e2 Af2) .trr b,
    (rel forward_transfer A2 B2 e2 Af2) .liftr b),
  witness ≔ a ↦ (
    (rel forward_comparison A2 B2 e2 Af2) .trr a,
    (rel forward_comparison A2 B2 e2 Af2) .liftr a))

def forward_right_section (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1)
  : CompatibleSection
      (forward_right_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2)
  ≔ (
  obs ≔ b ↦ (Bf2 .trr b, Bf2 .liftr b),
  wit ≔ a ↦ (w2 .trr a, w2 .liftr a))

def forward_left_spec (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1)
  : SectionSpec
  ≔ (
  A ≔ A1,
  B ≔ B1,
  e ≔ e1,
  O ≔ b ↦ Pair B0 (y ↦ B2 y b),
  Code ≔ a z ↦
    Pair (eq B0 (e0 .to (Af2 .trl a)) (z .fst))
      (p ↦
       eqd B0 (y ↦ B2 y (e1 .to a)) (e0 .to (Af2 .trl a)) (z .fst) p
         (e2 .to (Af2 .liftl a)) (z .snd)),
  c ≔ a ↦ local_left A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2 a,
  selected ≔ b ↦ (
    (rel forward_transfer A2 B2 e2 Af2) .trl b,
    (rel forward_transfer A2 B2 e2 Af2) .liftl b),
  witness ≔ a ↦ (
    (rel forward_comparison A2 B2 e2 Af2) .trl a,
    (rel forward_comparison A2 B2 e2 Af2) .liftl a))

def forward_left_section (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (Af0 : isFibrant A0) (Af1 : isFibrant A1)
  (Af2 : Br isFibrant A2 Af0 Af1) (Bf0 : isFibrant B0) (Bf1 : isFibrant B1)
  (Bf2 : Br isFibrant B2 Bf0 Bf1)
  (w0 : FibrancyComparison A0 B0 e0 Af0 Bf0)
  (w1 : FibrancyComparison A1 B1 e1 Af1 Bf1)
  (w2 : Br FibrancyComparison A2 B2 e2 Af2 Bf2 w0 w1)
  : CompatibleSection
      (forward_left_spec A0 A1 B0 B1 A2 B2 e0 e1 e2 Af0 Af1 Af2)
  ≔ (
  obs ≔ b ↦ (Bf2 .trl b, Bf2 .liftl b),
  wit ≔ a ↦ (w2 .trl a, w2 .liftl a))
