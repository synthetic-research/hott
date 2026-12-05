import "univalence"

def bad_beta (A B : Type) (f : A → B)
  (fe : (b : B) → isContr (Σ A (a ↦ Id B (f a) b)))
  (a : A) (b : B) : Id B ((univalence A B f fe) .trr a) b
  ≔ refl b
