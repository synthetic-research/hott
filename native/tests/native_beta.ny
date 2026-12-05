{` Candidate native HOTT conversion probe.
   Place beside test/black/hott.t/univalence.ny in Narya's repository.
   Not executed here. Run in default HOTT mode. `}
import "univalence"

def generic_beta (A B : Type) (f : A → B)
  (fe : (b : B) → isContr (Σ A (a ↦ Id B (f a) b)))
  (a : A) : Id B ((univalence A B f fe) .trr a) (f a)
  ≔ refl (f a)
