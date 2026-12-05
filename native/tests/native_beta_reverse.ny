import "univalence"

def generic_beta_reverse (A B : Type) (f : A → B)
  (fe : (b : B) → isContr (Σ A (a ↦ Id B (f a) b)))
  (b : B) : Id A ((univalence A B f fe) .trl b) (fe b .center .fst)
  ≔ refl (fe b .center .fst)
